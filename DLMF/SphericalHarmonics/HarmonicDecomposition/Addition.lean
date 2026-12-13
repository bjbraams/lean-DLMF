/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.HarmonicDecomposition.FunkHecke
import Mathlib.Topology.Algebra.MvPolynomial
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.SphericalHarmonics.FourierBessel
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating

/-!
# Addition of spherical harmonics

For `n ≥ 3` and `λ = (n-2)/2`, the dimension `(k+λ)/λ C_k^{(λ)}(1)` of the harmonic homogeneous
polynomials of degree `k` and the Funk–Hecke formula of
`DLMF.SphericalHarmonics.HarmonicDecomposition.FunkHecke` give the addition theorem
(Andrews–Askey–Roy, *Special Functions*, Theorem 9.6.3) for the unnormalized surface measure.
The three-dimensional (Legendre) form in `DLMF.SphericalHarmonics.ZonalTools` is the case
`n = 3`.

## Main results

* `ZonalDimension.harmonicHomogeneousDim_eq`: the dimension formula in Gegenbauer form.
* `ZonalDimension.addition_sphere`: `(ν/A) C_k^{(λ)}(ξ·η) = ∑ S_m(ξ) S_m(η)` for unit vectors,
  with `ν = (k+λ)/λ` and `A = |S^{n-1}|`.
* `spherical_addition_dimension`: the same identity in coordinates.

## Implementation notes

The defect `y ↦ (ν/A) C_k^{(λ)}(ξ·y) - ∑ S_m(ξ) S_m(y)` has squared norm
`(ν/A) C_k^{(λ)}(1) - ∑ S_m(ξ)²`, whose integral over `ξ` vanishes by the dimension formula.
-/
public section

open MvPolynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.SphericalHarmonics

namespace ZonalDimension

open Complex Metric Set Filter DLMF.OrthogonalPolynomials
open scoped Topology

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

/-- The Funk–Hecke inputs of the addition theorem in real form, with `ν = (k+λ)/λ`,
`λ = (n-2)/2`, `p = C_k^{(λ)}` on the real line and `A = |S^{n-1}|`:
`∫ p(ξ·y) S(y) dσ(y) = (A/ν) S(ξ)` and `∫ p(ξ·y)² dσ(y) = (A/ν) p(1)`. -/
theorem integral_re_ultrasphericalPolynomial_mul_eval_and_mul_self {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∀ S : MvPolynomial (Fin n) ℝ, S ∈ harmonicSubmodule _ ℝ k →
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
      (C_mem_harmonicSubmodule_zero n 1) ξ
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
    (hS : ∀ m, S m ∈ harmonicSubmodule _ ℝ k)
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
    (MvPolynomial.contDiff_eval_euclidean (S m)).continuous.comp continuous_subtype_val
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
  -- Funk–Hecke inputs
  have h1 : ∀ m ξ, ∫ y, p (t ξ y) * a m y ∂σ = A / ν * a m ξ := fun m ξ =>
    (integral_re_ultrasphericalPolynomial_mul_eval_and_mul_self hn k ξ).1 (S m) (hS m)
  have h0 : ∀ ξ, ∫ y, p (t ξ y) * p (t ξ y) ∂σ = A / ν * p 1 := fun ξ =>
    (integral_re_ultrasphericalPolynomial_mul_eval_and_mul_self hn k ξ).2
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
      integrable_zonal (continuous_const.mul
        ((hp_cont.comp (ht_cont ξ)).mul (hp_cont.comp (ht_cont ξ))))
    have hi2 : ∀ m, Integrable (fun y => (2 * c * a m ξ) * (p (t ξ y) * a m y)) σ :=
      fun m => integrable_zonal
        (continuous_const.mul ((hp_cont.comp (ht_cont ξ)).mul (ha_cont m)))
    have hi3 : ∀ m m', Integrable (fun y => (a m ξ * a m' ξ) * (a m y * a m' y)) σ :=
      fun m m' => integrable_zonal (continuous_const.mul ((ha_cont m).mul (ha_cont m')))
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
    have hia : ∀ m, Integrable (fun ξ => a m ξ ^ 2) σ := fun m =>
      integrable_zonal ((ha_cont m).pow 2)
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
  have hqz := eq_zero_of_integral_toSphere_eq_zero hq_cont hq0 hqint ξ
  have hFz : ∫ y, F ξ y ^ 2 ∂σ = 0 := by rw [hQ ξ]; exact hqz
  have hF0 := eq_zero_of_integral_toSphere_eq_zero ((hF_cont ξ).pow 2) (fun y => sq_nonneg _)
    hFz η
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hF0
  simp only [hF, sub_eq_zero] at this
  exact this

end ZonalDimension

/-- The addition formula for an orthonormal real harmonic basis in any dimension at least
three. Andrews–Askey–Roy, *Special Functions*, Theorem 9.6.3, p. 456.
The coefficient uses unnormalized surface area. -/
theorem spherical_addition_dimension {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (S : Fin (harmonicHomogeneousDim n k) → MvPolynomial (Fin n) ℝ)
    (hS : ∀ j, S j ∈ harmonicSubmodule _ ℝ k)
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

end DLMF.SphericalHarmonics
