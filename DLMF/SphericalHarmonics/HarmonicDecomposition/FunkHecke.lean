/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.Basic
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.SphericalHarmonics.ZonalTools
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
# The Funk–Hecke formula in dimension at least three

Gegenbauer polynomials reproduce harmonics on the sphere. Polynomial approximation
extends the resulting identity to continuous kernels in `funk_hecke_dimension`.
-/

public section

open MvPolynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.SphericalHarmonics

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
  rw [sum_mul_eq_inner, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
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
  have hb := eq_zero_of_forall_hasSum_pow_mul_eq_zero b (M * B + ‖e‖) (fun j => by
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
@[expose] def gegenbauerPoly (lam : ℂ) : ℕ → Polynomial ℂ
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
    (hS : S ∈ harmonicSubmodule _ ℝ k) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (j : ℕ) :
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
    rw [sum_mul_eq_inner]
    have := abs_real_inner_le_norm ξ.val y.val
    rwa [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere y, mul_one] at this
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  set G : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ :=
    fun j y => ultrasphericalPolynomial lam j (t y) * (ev y : ℂ) with hGdef
  have hev_cont : Continuous ev := (MvPolynomial.contDiff_eval_euclidean S).continuous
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
    have hpo := ballPoissonIntegral_eq_of_harmonicOnNhd (f := ev) (by omega)
      (MvPolynomial.harmonicOnNhd_eval_euclidean (mem_harmonicSubmodule_iff.mp hS).2 _)
      hev_cont.continuousOn hrx
    rw [hpo] at hI
    have hsm : ev (r • ξ.val) = r ^ k * ev ξ :=
      (mem_harmonicSubmodule_iff.mp hS).1.eval₂_const_mul (RingHom.id ℝ) (fun j => ξ.val j) r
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
    (P : MvPolynomial (Fin n) ℝ) (hP : P ∈ harmonicSubmodule _ ℝ k)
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
    rw [sum_mul_eq_inner]
    have := abs_real_inner_le_norm x.val y.val
    rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at this
  have hev_cont : Continuous ev := (MvPolynomial.contDiff_eval_euclidean P).continuous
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

end ZonalDimension

end DLMF.SphericalHarmonics
