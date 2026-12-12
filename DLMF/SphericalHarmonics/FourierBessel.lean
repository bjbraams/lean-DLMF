/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import DLMF.SphericalHarmonics.Basic
public import DLMF.SphericalHarmonics.PolarAndGaussianSubordination
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Fourier–Bessel reduction in arbitrary dimension

Andrews, Askey and Roy, *Special Functions*, §9.10. Fourier integrals have the
positive `2πi` sign, implemented by Mathlib's inverse Fourier transform. Sphere
integrals use unnormalized surface measure; the factor `ωₙ` of the normalized
book convention is therefore absent. Harmonic polynomials have arbitrary complex coefficients.
-/

public section

open MeasureTheory MvPolynomial Set Metric
open scoped Real SchwartzMap

noncomputable section

namespace DLMF.SphericalHarmonics

/-- The polynomial whose coefficients are the real parts of those of `P`. -/
noncomputable def reCoeffPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ m ∈ P.support, monomial m (P.coeff m).re

/-- The coefficients of `reCoeffPolynomial P` are the real parts of those of `P`. -/
theorem coeff_reCoeffPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (reCoeffPolynomial P).coeff m = (P.coeff m).re := by
  classical
  rw [reCoeffPolynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Complex.zero_re]

/-- A complex polynomial is `Re + i Im` of its real and imaginary coefficient parts. -/
theorem map_reCoeffPolynomial_add {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    map Complex.ofRealHom (reCoeffPolynomial P) +
      Complex.I • map Complex.ofRealHom (reCoeffPolynomial (-Complex.I • P)) = P := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul, coeff_map,
    coeff_reCoeffPolynomial, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
    Complex.I_im]
  apply Complex.ext <;> simp

/-- The real coefficient part of a complex harmonic homogeneous polynomial is harmonic
homogeneous of the same degree. -/
theorem reCoeffPolynomial_mem_harmonicSubmodule {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) :
    reCoeffPolynomial P ∈ harmonicSubmodule _ ℝ k := by
  refine mem_harmonicSubmodule_iff.mpr
    ⟨fun m hm => (mem_harmonicSubmodule_iff.mp hP).1 fun h => hm ?_, ?_⟩
  · rw [coeff_reCoeffPolynomial, h, Complex.zero_re]
  have hmap (R : MvPolynomial (Fin n) ℝ) : map Complex.ofRealHom (laplacian R) =
      ∑ i, pderiv i (pderiv i (map Complex.ofRealHom R)) := by
    simp [laplacian_apply, map_sum, pderiv_map]
  have h0 : ∑ i, pderiv i (pderiv i P) = 0 := by
    rw [← laplacian_apply]; exact (mem_harmonicSubmodule_iff.mp hP).2
  rw [← map_reCoeffPolynomial_add P] at h0
  simp only [map_add, Finset.sum_add_distrib, ← hmap] at h0
  ext m
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℂ => (p.coeff m).re) h0
  simpa [AddMonoidAlgebra.coeff_add, coeff_map, pderiv_map] using h1

/-- Evaluating the complexification of a real polynomial at a real point. -/
theorem eval_map_ofReal {n : ℕ} (R : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval (fun i => (x i : ℂ)) (map Complex.ofRealHom R) = (eval x R : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x R).symm

/-- A real harmonic homogeneous polynomial of positive degree has zero sphere mean. -/
theorem integral_sphere_eval_ofReal_of_mem_harmonicSubmodule {n k : ℕ} (hk : k ≠ 0)
    {R : MvPolynomial (Fin n) ℝ} (hR : R ∈ harmonicSubmodule _ ℝ k) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (eval (fun i => u.val i) R : ℂ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ harmonicSubmodule _ ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one _ _, by simp [laplacian_apply]⟩
  have h := harmonicHomogeneous_orthogonal hR h1 hk
  rw [sphericalHarmonicInner] at h
  rw [integral_complex_ofReal]
  simpa using h

/-- A complex harmonic homogeneous polynomial of positive degree has zero sphere mean. -/
theorem integral_sphere_eval_of_mem_harmonicSubmodule {n k : ℕ} (hk : k ≠ 0)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, eval (fun i => (u.val i : ℂ)) P
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have hc (Q : MvPolynomial (Fin n) ℂ) : Integrable (fun u : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin n)) 1 => eval (fun i => (u.val i : ℂ)) Q)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (MvPolynomial.continuous_eval Q).comp (by fun_prop)
  have hP' : -Complex.I • P ∈ harmonicSubmodule (Fin n) ℂ k := Submodule.smul_mem _ _ hP
  conv_lhs => rw [← map_reCoeffPolynomial_add P]
  simp only [map_add, smul_eval]
  rw [integral_add (hc _) ((hc _).const_mul _), integral_const_mul]
  simp only [eval_map_ofReal]
  rw [integral_sphere_eval_ofReal_of_mem_harmonicSubmodule hk
      (reCoeffPolynomial_mem_harmonicSubmodule hP),
    integral_sphere_eval_ofReal_of_mem_harmonicSubmodule hk
      (reCoeffPolynomial_mem_harmonicSubmodule hP'), mul_zero, add_zero]

/-- Polar coordinates for a radial factor times an angular factor, with unnormalized
surface measure. No integrability is needed: both sides are Bochner integrals of a product. -/
theorem integral_radial_mul_angular {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℂ)
    (H : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ * H (‖x‖⁻¹ • x) =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (n - 1) : ℝ) : ℂ) * f r := by
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by
      intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) h; simp at this⟩⟩
  calc ∫ x, f ‖x‖ * H (‖x‖⁻¹ • x) ∂μ
      = ∫ x : ({(0)}ᶜ : Set (EuclideanSpace ℝ (Fin n))), f ‖x.1‖ * H (‖x.1‖⁻¹ • x.1)
          ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x => f ‖x‖ * H (‖x‖⁻¹ • x), restrict_compl_singleton]
    _ = ∫ x, H x.1 * f x.2 ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin n)) - 1)) := by
        rw [← (μ.measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _) (fun x => H x.1 * f x.2)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [mul_comm]
    _ = _ := by
      rw [integral_prod_mul (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => H u)
        (fun r : Ioi (0 : ℝ) => f r)]
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal, finrank_euclideanSpace, Fintype.card_fin]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (n - 1)) • f a,
        setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
      · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), Complex.real_smul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal


/-- The unnormalized area `2 π^{n/2} / Γ(n/2)` of the unit sphere in `ℝⁿ`. -/
theorem toSphere_real_univ_euclidean {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity), Real.Gamma_add_one (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-! ### The Gaussian times a polynomial

For a polynomial `Q`, the inverse Fourier transform of `Q(x) e^{-π‖x‖²}` is
`e^{-π‖y‖²} (e^{Δ/(4π)} Q)(i y)`; the heat operator `e^{Δ/(4π)}` is a finite sum on
polynomials. It is proved by induction on `Q`, multiplication by `xᵢ` corresponding to the
derivative `(2πi)⁻¹ ∂ᵢ` of the transform. For a harmonic `Q` the heat operator is the identity. -/

namespace GaussianHarmonic

open scoped FourierTransform

variable {n : ℕ}

/-- `Δ(xᵢ Q) = xᵢ ΔQ + 2 ∂ᵢQ`. -/
theorem laplacian_X_mul (i : Fin n) (Q : MvPolynomial (Fin n) ℂ) :
    laplacian (X i * Q) = X i * laplacian Q + 2 * pderiv i Q := by
  classical
  rw [laplacian_mul, laplacian_X, zero_mul, zero_add, Finset.sum_eq_single i]
  · rw [pderiv_X_self, one_mul]; ring
  · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj), zero_mul]
  · simp

/-- The Laplacian commutes with partial derivatives. -/
theorem laplacian_pderiv (i : Fin n) (Q : MvPolynomial (Fin n) ℂ) :
    laplacian (pderiv i Q) = pderiv i (laplacian Q) := by
  simp only [laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm i j (pderiv j Q), pderiv_comm i j Q]

/-- `Δʲ⁺¹(xᵢ Q) = xᵢ Δʲ⁺¹Q + 2(j+1) ∂ᵢΔʲQ`. -/
theorem iterate_laplacian_X_mul (i : Fin n) (j : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    laplacian^[j + 1] (X i * Q) =
      X i * laplacian^[j + 1] Q + (2 * (j + 1) : ℂ) • pderiv i (laplacian^[j] Q) := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, Nat.cast_zero, mul_one]
    rw [laplacian_X_mul, smul_eq_C_mul, map_ofNat]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, laplacian_X_mul, map_smul, laplacian_pderiv,
      ← Function.iterate_succ_apply' laplacian, ← Function.iterate_succ_apply' laplacian]
    rw [smul_eq_C_mul, smul_eq_C_mul, two_mul (pderiv i _)]
    push_cast
    simp only [map_add, map_mul, map_ofNat, map_one]
    ring

/-- Each Laplacian lowers the total degree. -/
theorem totalDegree_iterate_laplacian_le (j : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    (laplacian^[j] Q).totalDegree ≤ Q.totalDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', laplacian_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    have h1 := totalDegree_pderiv_le i (laplacian^[j] Q)
    have h2 := totalDegree_pderiv_le i (pderiv i (laplacian^[j] Q))
    omega

/-- Beyond the total degree, iterated Laplacians vanish. -/
theorem iterate_laplacian_eq_zero {j : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hj : Q.totalDegree < j) :
    laplacian^[j] Q = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := totalDegree_iterate_laplacian_le k Q
  have hc : laplacian^[k] Q = C ((laplacian^[k] Q).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [Function.iterate_succ_apply', hc, laplacian_C]

/-- The truncated heat operator `∑_{j<N} cʲ/j! Δʲ`. -/
noncomputable def heatSum (c : ℂ) (N : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ j ∈ Finset.range N, (c ^ j / j.factorial) • laplacian^[j] Q

/-- Commutation of the truncated heat operator with multiplication by `xᵢ`. -/
theorem heatSum_X_mul (c : ℂ) (N : ℕ) (i : Fin n) (Q : MvPolynomial (Fin n) ℂ) :
    heatSum c (N + 1) (X i * Q) =
      X i * heatSum c (N + 1) Q + (2 * c) • pderiv i (heatSum c N Q) := by
  have hcoef (k : ℕ) : c ^ (k + 1) / ((k + 1).factorial : ℂ) * (2 * (k + 1)) =
      2 * c * (c ^ k / k.factorial) := by
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  simp only [heatSum]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add (X i)]
  simp only [iterate_laplacian_X_mul, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    map_sum, Finset.smul_sum, mul_smul_comm, smul_smul, Derivation.map_smul, hcoef,
    Function.iterate_zero, id]
  rw [add_right_comm]

/-- The heat operator fixes constants. -/
theorem heatSum_C (c : ℂ) (N : ℕ) (a : ℂ) (hN : 0 < N) :
    heatSum c N (C a : MvPolynomial (Fin n) ℂ) = C a := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [heatSum, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [iterate_laplacian_eq_zero (by simp), smul_zero]]
  simp

/-- The heat operator fixes harmonic polynomials. -/
theorem heatSum_eq_self_of_laplacian (c : ℂ) (N : ℕ) {Q : MvPolynomial (Fin n) ℂ} (hN : 0 < N)
    (hQ : laplacian Q = 0) : heatSum c N Q = Q := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [heatSum, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hQ, Function.iterate_fixed (map_zero _), smul_zero]]
  simp

/-- Truncations beyond the total degree agree. -/
theorem heatSum_eq_of_lt (c : ℂ) {N M : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hN : Q.totalDegree < N)
    (hM : Q.totalDegree < M) : heatSum c N Q = heatSum c M Q := by
  have key {N : ℕ} (hN : Q.totalDegree < N) :
      heatSum c N Q = heatSum c (Q.totalDegree + 1) Q := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun j _ hj' => ?_).symm
    simp only [Finset.mem_range, not_lt] at hj'
    rw [iterate_laplacian_eq_zero (by omega), smul_zero]
  rw [key hN, key hM]

open scoped SchwartzMap FourierTransform

/-- Polynomial evaluation at real points has temperate growth. -/
theorem hasTemperateGrowth_eval (Q : MvPolynomial (Fin n) ℂ) :
    (fun x : EuclideanSpace ℝ (Fin n) => eval (fun i => (x i : ℂ)) Q).HasTemperateGrowth := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine hp.mul ?_
    exact Complex.hasTemperateGrowth_ofReal.comp
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasTemperateGrowth)

/-- The derivative of a polynomial along a complex line. -/
theorem hasDerivAt_eval_line (Q : MvPolynomial (Fin n) ℂ) (v w : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun k => v k + (s : ℂ) * w k) Q)
      (∑ k, w k * eval (fun k => v k + (t : ℂ) * w k) (pderiv k Q)) t := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact h
  | mul_X p i hp =>
    classical
    have hl : HasDerivAt (fun s : ℝ => v i + (s : ℂ) * w i) (w i) t := by
      simpa using
        ((hasDerivAt_id (t : ℂ)).comp_ofReal (z := t)).mul_const (w i) |>.const_add (v i)
    have h := hp.mul hl
    simp only [map_mul, eval_X]
    convert h using 1
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X, smul_eq_mul,
      Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_mul, apply_ite (eval _), map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib]
    have hB : ∀ x, w x * ((v i + t * w i) * eval (fun k => v k + t * w k) (pderiv x p)) =
        w x * eval (fun k => v k + t * w k) (pderiv x p) * v i +
          w x * eval (fun k => v k + t * w k) (pderiv x p) * (t * w i) := fun x => by ring
    simp only [hB]
    ring

open Complex

/-- The positive real number `π` as a Gaussian parameter. -/
theorem zero_lt_re_pi : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos

/-- The Schwartz function `x ↦ Q(x) e^{-π‖x‖²}`. -/
noncomputable def polyGaussian (Q : MvPolynomial (Fin n) ℂ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin n) => eval (fun i => (x i : ℂ)) Q)
    (SchwartzMap.gaussian zero_lt_re_pi)

/-- The values of `polyGaussian Q`. -/
theorem polyGaussian_apply (Q : MvPolynomial (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    polyGaussian Q x = eval (fun i => (x i : ℂ)) Q * cexp (-Real.pi * ‖x‖ ^ 2) := by
  rw [polyGaussian, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval Q),
    SchwartzMap.gaussian_apply, smul_eq_mul]

/-- The inverse Fourier transform of a constant times the Gaussian. -/
theorem fourierInv_polyGaussian_C (a : ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (polyGaussian (C a : MvPolynomial (Fin n) ℂ)) y = cexp (-Real.pi * ‖y‖ ^ 2) * a := by
  have h : polyGaussian (C a : MvPolynomial (Fin n) ℂ) =
      a • SchwartzMap.gaussian zero_lt_re_pi := by
    ext x; simp [polyGaussian_apply]
  rw [h, FourierTransform.fourierInv_smul, smul_apply, SchwartzMap.fourierInv_gaussian,
    smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hpi, one_cpow, one_mul, mul_comm]
  congr 2
  field_simp

open LineDeriv in
/-- Multiplication by `xᵢ` is `(2πi)⁻¹ ∂ᵢ` after the inverse Fourier transform. -/
theorem lineDerivOp_fourierInv_polyGaussian (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (𝓕⁻ (polyGaussian p)) =
      (2 * Real.pi * I) • 𝓕⁻ (polyGaussian (p * X i)) := by
  rw [SchwartzMap.lineDerivOp_fourierInv_eq, FourierTransform.fourierInv_smul]
  congr 2
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left _),
    polyGaussian_apply, polyGaussian_apply, EuclideanSpace.inner_single_right]
  simp only [map_mul, eval_X, conj_trivial, one_mul, Complex.real_smul]
  ring

/-- The derivative of the Gaussian along a line. -/
theorem hasDerivAt_gaussian_line (y m : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => cexp (-Real.pi * ‖y + t • m‖ ^ 2))
      (cexp (-Real.pi * ‖y‖ ^ 2) * (-Real.pi * (2 * inner ℝ y m : ℝ))) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • m) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add y
  have hn := (hline.norm_sq).ofReal_comp
  have he := (hn.const_mul (-(Real.pi : ℂ))).cexp
  simp only [zero_smul, add_zero] at he
  convert he using 2 <;> push_cast <;> ring

open LineDeriv in
/-- The induction step of `fourierInv_polyGaussian`: multiplication by `xᵢ`. -/
theorem fourierInv_polyGaussian_mul_X (p : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (H : MvPolynomial (Fin n) ℂ)
    (hp : ∀ y, 𝓕⁻ (polyGaussian p) y =
      cexp (-Real.pi * ‖y‖ ^ 2) * eval (fun k => I * (y k : ℂ)) H)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (polyGaussian (p * X i)) y = cexp (-Real.pi * ‖y‖ ^ 2) *
      (I * y i * eval (fun k => I * (y k : ℂ)) H +
        (2 * Real.pi : ℂ)⁻¹ * eval (fun k => I * (y k : ℂ)) (pderiv i H)) := by
  classical
  set m : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  set G : EuclideanSpace ℝ (Fin n) → ℂ := fun y =>
    cexp (-Real.pi * ‖y‖ ^ 2) * eval (fun k => I * (y k : ℂ)) H
  have hfun : ((𝓕⁻ (polyGaussian p) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) = G := funext hp
  have hstep := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) => f y)
    (lineDerivOp_fourierInv_polyGaussian p i)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_apply, smul_eq_mul, hfun] at hstep
  have hline : HasDerivAt (fun t : ℝ => y + t • m) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add y
  have hd1 : HasDerivAt (fun t : ℝ => G (y + t • m)) (fderiv ℝ G y m) 0 := by
    have hdiff : DifferentiableAt ℝ G y := by
      rw [← hfun]; exact (𝓕⁻ (polyGaussian p)).differentiableAt
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hG : (fun t : ℝ => G (y + t • m)) = fun t : ℝ => cexp (-Real.pi * ‖y + t • m‖ ^ 2) *
      eval (fun k => I * (y k : ℂ) + (t : ℂ) * (I * (m k : ℂ))) H := by
    funext t
    have hv : (fun k => I * (((y + t • m) k : ℝ) : ℂ)) =
        fun k => I * (y k : ℂ) + (t : ℂ) * (I * (m k : ℂ)) := funext fun k => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [G, hv]
  have hd2 := (hasDerivAt_gaussian_line y m).mul (hasDerivAt_eval_line H
    (fun k => I * (y k : ℂ)) (fun k => I * (m k : ℂ)) 0)
  rw [hG] at hd1
  have hu := hd1.unique hd2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_smul, m, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_self, add_zero] at hu
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  rw [← mul_right_inj' h2, ← hstep, hu]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The heat operator is additive. -/
theorem heatSum_add (c : ℂ) (N : ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    heatSum c N (p + q) = heatSum c N p + heatSum c N q := by
  simp [heatSum, iterate_map_add, smul_add, Finset.sum_add_distrib]

/-- The inverse Fourier transform of `Q(x) e^{-π‖x‖²}` is `e^{-π‖y‖²} (e^{Δ/(4π)} Q)(i y)`. -/
theorem fourierInv_polyGaussian (Q : MvPolynomial (Fin n) ℂ) (N : ℕ) (hN : Q.totalDegree < N)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (polyGaussian Q) y = cexp (-Real.pi * ‖y‖ ^ 2) *
      eval (fun k => I * (y k : ℂ)) (heatSum (1 / (4 * Real.pi)) N Q) := by
  induction Q using MvPolynomial.induction_on generalizing N y with
  | C a =>
    rw [fourierInv_polyGaussian_C, heatSum_C _ _ _ (by simpa using hN), eval_C]
  | add p q hp hq =>
    set M := max N (max p.totalDegree q.totalDegree) + 1
    have hpg : polyGaussian (p + q) = polyGaussian p + polyGaussian q := by
      ext x; simp [polyGaussian_apply, add_mul]
    rw [hpg, FourierTransform.fourierInv_add, add_apply, hp M (by omega) y,
      hq M (by omega) y, ← mul_add, ← map_add, ← heatSum_add,
      heatSum_eq_of_lt _ (show (p + q).totalDegree < M by omega) hN]
  | mul_X p i hp =>
    set M := max N (p.totalDegree + 1)
    rw [fourierInv_polyGaussian_mul_X p i _ (hp (M + 1) (by omega)),
      heatSum_eq_of_lt _ hN (show (p * X i).totalDegree < M + 1 by omega), mul_comm p,
      heatSum_X_mul, heatSum_eq_of_lt _ (show p.totalDegree < M by omega)
        (show p.totalDegree < M + 1 by omega)]
    simp only [map_add, map_mul, eval_X, smul_eval]
    congr 2
    field_simp
    ring


/-- `polyGaussian` is additive in the polynomial. -/
theorem polyGaussian_add (p q : MvPolynomial (Fin n) ℂ) :
    polyGaussian (p + q) = polyGaussian p + polyGaussian q := by
  ext x; simp [polyGaussian_apply, add_mul]

/-- `polyGaussian` commutes with scalars. -/
theorem polyGaussian_C_mul (a : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    polyGaussian (C a * q) = a • polyGaussian q := by
  ext x; simp [polyGaussian_apply, mul_assoc]

/-- The Gaussian moment `∫ Q(x) e^{-π‖x‖²} dx`, as the inverse Fourier transform at `0`. -/
noncomputable def gaussMoment (Q : MvPolynomial (Fin n) ℂ) : ℂ := 𝓕⁻ (polyGaussian Q) 0

/-- The Gaussian moment is the constant term of the heat operator. -/
theorem gaussMoment_eq (Q : MvPolynomial (Fin n) ℂ) {N : ℕ} (hN : Q.totalDegree < N) :
    gaussMoment Q = eval 0 (heatSum (1 / (4 * Real.pi)) N Q) := by
  rw [gaussMoment, fourierInv_polyGaussian Q N hN]
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.exp_zero, one_mul]
  rfl

/-- `gaussMoment` is additive. -/
theorem gaussMoment_add (p q : MvPolynomial (Fin n) ℂ) :
    gaussMoment (p + q) = gaussMoment p + gaussMoment q := by
  rw [gaussMoment, polyGaussian_add, FourierTransform.fourierInv_add, add_apply]; rfl

/-- `gaussMoment` is homogeneous under constants. -/
theorem gaussMoment_C_mul (a : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    gaussMoment (C a * q) = a * gaussMoment q := by
  rw [gaussMoment, polyGaussian_C_mul, FourierTransform.fourierInv_smul, smul_apply,
    smul_eq_mul]; rfl

/-- `gaussMoment 0 = 0`. -/
theorem gaussMoment_zero : gaussMoment (0 : MvPolynomial (Fin n) ℂ) = 0 := by
  simpa using gaussMoment_C_mul (n := n) 0 0

/-- `gaussMoment` commutes with finite sums. -/
theorem gaussMoment_sum {ι : Type*} (s : Finset ι) (q : ι → MvPolynomial (Fin n) ℂ) :
    gaussMoment (∑ i ∈ s, q i) = ∑ i ∈ s, gaussMoment (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussMoment_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gaussMoment_add, ih]

/-- The Gaussian moment of a constant is the constant (unit Gaussian mass). -/
theorem gaussMoment_C (a : ℂ) : gaussMoment (C a : MvPolynomial (Fin n) ℂ) = a := by
  rw [gaussMoment, fourierInv_polyGaussian_C]; simp

/-- Iterated Laplacians commute with partial derivatives. -/
theorem iterate_laplacian_pderiv (i : Fin n) (j : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    laplacian^[j] (pderiv i Q) = pderiv i (laplacian^[j] Q) := by
  induction j generalizing Q with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      laplacian_pderiv, ih]

/-- Gaussian integration by parts: `∫ xᵢ Q e^{-π‖x‖²} = (2π)⁻¹ ∫ ∂ᵢQ e^{-π‖x‖²}`. -/
theorem gaussMoment_mul_X (Q : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    gaussMoment (Q * X i) = (2 * Real.pi : ℂ)⁻¹ * gaussMoment (pderiv i Q) := by
  have h := fourierInv_polyGaussian_mul_X Q i _
    (fourierInv_polyGaussian Q (Q.totalDegree + 1) (Nat.lt_succ_self _)) 0
  have hd : (pderiv i Q).totalDegree < Q.totalDegree + 1 := by
    have := totalDegree_pderiv_le i Q; omega
  rw [gaussMoment, h, gaussMoment_eq _ hd]
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.exp_zero, one_mul, zero_mul,
    zero_add, heatSum, map_sum, Derivation.map_smul, iterate_laplacian_pderiv]
  rfl

/-- A harmonic polynomial of positive degree has Gaussian moment zero. -/
theorem gaussMoment_eq_zero_of_harmonic {k : ℕ} (hk : k ≠ 0) {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) : gaussMoment P = 0 := by
  have hh := mem_harmonicSubmodule_iff.mp hP
  rw [gaussMoment_eq P (Nat.lt_succ_self _),
    heatSum_eq_self_of_laplacian _ _ (Nat.succ_pos _) hh.2, MvPolynomial.eval_zero,
    constantCoeff_eq]
  exact hh.1.coeff_eq_zero (by simpa using Ne.symm hk)


/-- The linear form `∑ ηᵢ xᵢ`. -/
noncomputable def linForm (η : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, C (η i) * X i

/-- The directional derivative `∑ ηᵢ ∂ᵢ`. -/
noncomputable def dirDeriv (η : Fin n → ℂ) (R : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ i, C (η i) * pderiv i R

/-- The partial derivatives of the linear form `∑ ηᵢ Xᵢ`. -/
theorem pderiv_linForm (η : Fin n → ℂ) (i : Fin n) : pderiv i (linForm η) = C (η i) := by
  classical
  simp [linForm, pderiv_X, Pi.single_apply]

/-- Gaussian integration by parts against the linear form. -/
theorem gaussMoment_linForm_mul (η : Fin n → ℂ) (R : MvPolynomial (Fin n) ℂ) :
    gaussMoment (linForm η * R) = (2 * Real.pi : ℂ)⁻¹ * gaussMoment (dirDeriv η R) := by
  have h : linForm η * R = ∑ i, C (η i) * (R * X i) := by
    rw [linForm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, gaussMoment_sum, dirDeriv, gaussMoment_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gaussMoment_C_mul, gaussMoment_C_mul, gaussMoment_mul_X]
  ring

/-- The directional derivative of `ℓ^{m+1} R` for the linear form `ℓ` with `∑ ηᵢ² = 1`. -/
theorem dirDeriv_pow_mul (η : Fin n → ℂ) (hη : ∑ i, η i ^ 2 = 1) (m : ℕ)
    (R : MvPolynomial (Fin n) ℂ) :
    dirDeriv η (linForm η ^ (m + 1) * R) =
      C ((m + 1 : ℕ) : ℂ) * (linForm η ^ m * R) + linForm η ^ (m + 1) * dirDeriv η R := by
  have hs : ∑ i, C (η i) * C (η i) = (1 : MvPolynomial (Fin n) ℂ) := by
    simp_rw [← map_mul, ← map_sum, ← sq, hη, map_one]
  simp only [dirDeriv, Derivation.leibniz, Derivation.leibniz_pow, pderiv_linForm, smul_eq_mul,
    Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · have : ∀ i, C (η i) * (R * ((m + 1) • (linForm η ^ m * C (η i)))) =
        C ((m + 1 : ℕ) : ℂ) * (linForm η ^ m * R) * (C (η i) * C (η i)) := fun i => by
      rw [nsmul_eq_mul, map_natCast]; push_cast; ring
    simp_rw [this, ← Finset.mul_sum, hs, mul_one]
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The two-step recursion for Gaussian moments of `ℓ^m R`. -/
theorem gaussMoment_linForm_pow_add_two (η : Fin n → ℂ) (hη : ∑ i, η i ^ 2 = 1) (m : ℕ)
    (R : MvPolynomial (Fin n) ℂ) :
    gaussMoment (linForm η ^ (m + 2) * R) = (2 * Real.pi : ℂ)⁻¹ *
      ((m + 1 : ℂ) * gaussMoment (linForm η ^ m * R) +
        gaussMoment (linForm η ^ (m + 1) * dirDeriv η R)) := by
  rw [pow_succ', mul_assoc, gaussMoment_linForm_mul, dirDeriv_pow_mul η hη, gaussMoment_add,
    gaussMoment_C_mul]
  push_cast; ring

/-- The directional derivative of a harmonic polynomial is harmonic of one degree less. -/
theorem dirDeriv_mem_harmonicSubmodule (η : Fin n → ℂ) {k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) :
    dirDeriv η P ∈ harmonicSubmodule (Fin n) ℂ (k - 1) := by
  have hh := mem_harmonicSubmodule_iff.mp hP
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_harmonicSubmodule_iff.mpr ⟨hh.1.pderiv, ?_⟩)
  rw [laplacian_pderiv, hh.2, map_zero]

/-- The directional derivative of a constant vanishes. -/
theorem dirDeriv_eq_zero_of_harmonic_zero (η : Fin n → ℂ) {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ 0) : dirDeriv η P = 0 := by
  have hh := mem_harmonicSubmodule_iff.mp hP
  have hc : P = C (P.coeff 0) := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact totalDegree_eq_zero_iff_eq_C.mp (hh.1.totalDegree h0)
  rw [dirDeriv, hc]
  simp

/-- Euler's identity for the directional derivative at `η`. -/
theorem eval_dirDeriv (η : Fin n → ℂ) {k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) : eval η (dirDeriv η P) = k * eval η P := by
  have h := congrArg (eval η) hP.sum_X_mul_pderiv
  simpa [dirDeriv, map_sum, nsmul_eq_mul] using h


/-- `∫ ℓ^m P e^{-π‖x‖²} = 0` for harmonic `P` of degree `k` when `m < k` or `m + k` is odd. -/
theorem gaussMoment_linForm_pow_mul_eq_zero (η : Fin n → ℂ) (hη : ∑ i, η i ^ 2 = 1) (m : ℕ) :
    ∀ {k : ℕ} {P : MvPolynomial (Fin n) ℂ}, P ∈ harmonicSubmodule (Fin n) ℂ k →
      (m < k ∨ Odd (m + k)) → gaussMoment (linForm η ^ m * P) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k P hP hmk
  match m, ih, hmk with
  | 0, _, hmk =>
    rw [pow_zero, one_mul]
    exact gaussMoment_eq_zero_of_harmonic (by rcases hmk with h | h <;> grind) hP
  | 1, ih, hmk =>
    rw [pow_one, gaussMoment_linForm_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [dirDeriv_eq_zero_of_harmonic_zero η hP, gaussMoment_zero, mul_zero]
    · rw [← one_mul (dirDeriv η P), ← pow_zero (linForm η),
        ih 0 (by omega) (dirDeriv_mem_harmonicSubmodule η hP)
          (by rcases hmk with h | h <;> [left; right] <;> grind), mul_zero]
  | m + 2, ih, hmk =>
    rw [gaussMoment_linForm_pow_add_two η hη, ih m (by omega) hP
      (by rcases hmk with h | h <;> [left; right] <;> grind)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [dirDeriv_eq_zero_of_harmonic_zero η hP, mul_zero, mul_zero, gaussMoment_zero]
      simp
    · rw [ih (m + 1) (by omega) (dirDeriv_mem_harmonicSubmodule η hP)
        (by rcases hmk with h | h <;> [left; right] <;> grind)]
      simp


/-- The constant term of a harmonic polynomial of degree zero. -/
theorem eq_C_of_harmonic_zero {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ 0) : P = C (P.coeff 0) := by
  by_cases h0 : P = 0
  · simp [h0]
  · exact totalDegree_eq_zero_iff_eq_C.mp ((mem_harmonicSubmodule_iff.mp hP).1.totalDegree h0)

/-- `∫ ℓ^{k+2j} P e^{-π‖x‖²} = (2π)^{-(k+j)} (k+2j)!/(2ʲ j!) P(η)` for harmonic `P` of
degree `k` and `η·η = 1`. -/
theorem gaussMoment_linForm_pow_mul (η : Fin n → ℂ) (hη : ∑ i, η i ^ 2 = 1) (N : ℕ) :
    ∀ {k j : ℕ} {P : MvPolynomial (Fin n) ℂ}, k + 2 * j = N →
      P ∈ harmonicSubmodule (Fin n) ℂ k →
      gaussMoment (linForm η ^ N * P) = (2 * Real.pi : ℂ)⁻¹ ^ (k + j) *
        ((k + 2 * j).factorial / (2 ^ j * j.factorial)) * eval η P := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro k j P hN hP
  match N, ih, hN with
  | 0, _, hN =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    rw [eq_C_of_harmonic_zero hP]
    simp [gaussMoment_C]
  | 1, ih, hN =>
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ j = 0 := by omega
    rw [pow_one, gaussMoment_linForm_mul, ← one_mul (dirDeriv η P), ← pow_zero (linForm η),
      ih 0 (by omega) (k := 0) (j := 0) rfl (dirDeriv_mem_harmonicSubmodule η hP),
      eval_dirDeriv η (mem_harmonicSubmodule_iff.mp hP).1]
    simp
  | m + 2, ih, hN =>
    have hE := eval_dirDeriv η (mem_harmonicSubmodule_iff.mp hP).1
    rw [gaussMoment_linForm_pow_add_two η hη]
    rcases j with _ | j'
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [gaussMoment_linForm_pow_mul_eq_zero η hη m hP (Or.inl (by omega)),
        ih (m + 1) (by omega) (k := k') (j := 0) (by omega)
          (dirDeriv_mem_harmonicSubmodule η hP), hE,
        show k' + 1 + 2 * 0 = (k' + 2 * 0) + 1 by ring, Nat.factorial_succ]
      generalize (2 * (Real.pi : ℂ))⁻¹ = x
      push_cast
      ring_nf
    · rw [ih m (by omega) (k := k) (j := j') (by omega) hP]
      rcases k with _ | k'
      · rw [dirDeriv_eq_zero_of_harmonic_zero η hP, mul_zero, gaussMoment_zero,
          show 0 + 2 * (j' + 1) = (0 + 2 * j') + 1 + 1 by ring, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ j']
        obtain rfl : m = 0 + 2 * j' := by omega
        generalize (2 * (Real.pi : ℂ))⁻¹ = x
        push_cast
        field_simp
        ring
      · rw [ih (m + 1) (by omega) (k := k') (j := j' + 1) (by omega)
          (dirDeriv_mem_harmonicSubmodule η hP), hE,
          show k' + 1 + 2 * (j' + 1) = (k' + 1 + 2 * j') + 1 + 1 by ring,
          show k' + 2 * (j' + 1) = (k' + 1 + 2 * j') + 1 by ring,
          Nat.factorial_succ (k' + 1 + 2 * j' + 1), Nat.factorial_succ (k' + 1 + 2 * j'),
          Nat.factorial_succ j']
        obtain rfl : m = k' + 1 + 2 * j' := by omega
        generalize (2 * (Real.pi : ℂ))⁻¹ = x
        push_cast
        field_simp
        ring


/-- The radial Gaussian integral `∫₀^∞ r^{n-1} e^{-πr²} r^d dr = Γ((n+d)/2) / (2 π^{(n+d)/2})`. -/
theorem integral_radial_gaussian (hn : 1 ≤ n) (d : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ),
        ((r ^ (n - 1) : ℝ) : ℂ) * (cexp (-Real.pi * (r : ℂ) ^ 2) * (r : ℂ) ^ d) =
      ((Real.Gamma (((n : ℝ) + d) / 2) / (2 * Real.pi ^ (((n : ℝ) + d) / 2)) : ℝ) : ℂ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ) - 1 + d) (b := Real.pi)
    two_pos (by linarith [show (0 : ℝ) ≤ d by positivity]) Real.pi_pos
  have hq : (n : ℝ) - 1 + d + 1 = n + d := by ring
  rw [hq] at h
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r : ℝ =>
      ((r ^ ((n : ℝ) - 1 + d) * Real.exp (-Real.pi * r ^ (2 : ℝ)) : ℝ) : ℂ)) fun r hr => ?_,
    integral_complex_ofReal, h, neg_div, Real.rpow_neg Real.pi_pos.le]
  · congr 1
    field_simp
  · have hr : 0 < r := hr
    beta_reduce
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_two,
      show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hn]; ring, Real.rpow_natCast]
    push_cast
    ring


/-- Polar coordinates for the Gaussian moment of a homogeneous polynomial of degree `d`. -/
theorem gaussMoment_eq_sphere (hn : 1 ≤ n) {d : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous d) :
    gaussMoment Q = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        eval (fun i => (u.val i : ℂ)) Q ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
      ((Real.Gamma (((n : ℝ) + d) / 2) / (2 * Real.pi ^ (((n : ℝ) + d) / 2)) : ℝ) : ℂ) := by
  rw [← integral_radial_gaussian hn d, gaussMoment, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) => polyGaussian Q x) = fun x =>
      (fun s : ℝ => cexp (-Real.pi * (s : ℂ) ^ 2) * (s : ℂ) ^ d) ‖x‖ *
        (fun y : EuclideanSpace ℝ (Fin n) => eval (fun i => (y i : ℂ)) Q) (‖x‖⁻¹ • x) := by
    funext x
    rw [polyGaussian_apply]
    have h := hQ.eval_smul (‖x‖ : ℂ) (fun i => (((‖x‖⁻¹ • x : EuclideanSpace ℝ (Fin n)) i : ℝ) : ℂ))
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero, inv_zero, zero_smul, PiLp.zero_apply, Complex.ofReal_zero] at h ⊢
      have h' : eval (fun _ => (0 : ℂ)) Q = 0 ^ d * eval (fun _ => (0 : ℂ)) Q := h
      linear_combination cexp (-(Real.pi : ℂ) * 0 ^ 2) * h'
    · have hx' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      have hv : ((‖x‖ : ℂ) • fun i => (((‖x‖⁻¹ • x : EuclideanSpace ℝ (Fin n)) i : ℝ) : ℂ)) =
          fun i => (x i : ℂ) := funext fun i => by
        simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, Complex.ofReal_mul,
          Complex.ofReal_inv]
        field_simp
      rw [hv] at h
      rw [h]
      ring
  rw [hcongr]
  exact integral_radial_mul_angular hn (fun s : ℝ => cexp (-Real.pi * (s : ℂ) ^ 2) * (s : ℂ) ^ d)
    (fun y : EuclideanSpace ℝ (Fin n) => eval (fun i => (y i : ℂ)) Q)

end GaussianHarmonic

/-- The spherical exponential transform of a harmonic polynomial.
Andrews–Askey–Roy, *Special Functions*, Lemma 9.10.2,
with unnormalized surface measure. The entire
normalized Bessel form includes every complex frequency, including zero. -/
theorem integral_sphere_exp_mul_harmonic {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (r : ℂ) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Complex.exp (2 * Real.pi * Complex.I * r * (∑ i, ξ.val i * η.val i)) *
        eval (fun i => (ξ.val i : ℂ)) P
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi * Complex.I * r) ^ k *
        Complex.regularizedHGFun ∅ {k + (n : ℂ) / 2} (-(Real.pi * r) ^ 2) *
        eval (fun i => (η.val i : ℂ)) P := by
  open GaussianHarmonic in
  have hn1 : 1 ≤ n := by omega
  set ηc : Fin n → ℂ := fun i => ((η : EuclideanSpace ℝ (Fin n)) i : ℂ) with hηc
  have hinner (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (∑ i, ξ.val i * η.val i) = inner ℝ (ξ : EuclideanSpace ℝ (Fin n)) η := by
    simp [PiLp.inner_apply, mul_comm]
  have hη : ∑ i, ηc i ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq (η : EuclideanSpace ℝ (Fin n))
    rw [mem_sphere_zero_iff_norm.mp η.2] at h
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_pow] at h
    simp only [hηc, sq]
    exact_mod_cast h
  set t : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ :=
    fun ξ => ((∑ i, ξ.val i * η.val i : ℝ) : ℂ) with ht
  set g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ :=
    fun ξ => eval (fun i => (ξ.val i : ℂ)) P with hg
  have htc : Continuous t := by fun_prop
  have hgc : Continuous g := (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have ht1 (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖t ξ‖ ≤ 1 := by
    rw [ht, Complex.norm_real, hinner, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.mp ξ.2, mem_sphere_zero_iff_norm.mp η.2, one_mul]
  have hser := hasSum_integral_sphere_exp_mul (2 * Real.pi * Complex.I * r) t g htc hgc ht1
  have hlin : (linForm ηc).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hhom (m : ℕ) : (linForm ηc ^ m * P).IsHomogeneous (1 * m + k) :=
    (hlin.pow m).mul (mem_harmonicSubmodule_iff.mp hP).1
  set R : ℕ → ℂ := fun d =>
    ((Real.Gamma (((n : ℝ) + d) / 2) / (2 * Real.pi ^ (((n : ℝ) + d) / 2)) : ℝ) : ℂ) with hR
  have hRne (d : ℕ) : R d ≠ 0 := by
    rw [hR, Complex.ofReal_ne_zero]
    have : 0 < ((n : ℝ) + d) / 2 := by positivity
    exact (div_pos (Real.Gamma_pos_of_pos this) (by positivity)).ne'
  set a : ℕ → ℂ := fun m => ∫ ξ, t ξ ^ m * g ξ
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have ha (m : ℕ) : a m * R (1 * m + k) = gaussMoment (linForm ηc ^ m * P) := by
    rw [gaussMoment_eq_sphere hn1 (hhom m)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [ht, hg, linForm, map_mul, map_pow, map_sum, eval_C, eval_X, hηc]
    push_cast
    simp only [mul_comm]
  have ha0 (m : ℕ) (hm : m < k ∨ Odd (m + k)) : a m = 0 := by
    have h := ha m
    rw [gaussMoment_linForm_pow_mul_eq_zero ηc hη m hP hm] at h
    exact (mul_eq_zero.mp h).resolve_right (hRne _)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hval (j : ℕ) : (2 * Real.pi * Complex.I * r) ^ (k + 2 * j) / (k + 2 * j).factorial *
      a (k + 2 * j) = 2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi * Complex.I * r) ^ k *
        eval ηc P * ((-(Real.pi * r) ^ 2) ^ j /
          (j.factorial * Complex.Gamma ((k + (n : ℂ) / 2) + j))) := by
    have hga := ha (k + 2 * j)
    rw [gaussMoment_linForm_pow_mul ηc hη (k + 2 * j) rfl hP] at hga
    have hR' : R (1 * (k + 2 * j) + k) = Complex.Gamma ((k + (n : ℂ) / 2) + j) /
        (2 * ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (k + j))) := by
      simp only [hR]
      rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
        Complex.ofReal_cpow Real.pi_pos.le, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hpi]
      push_cast
      congr 2 <;> ring_nf
    have hG : Complex.Gamma ((k + (n : ℂ) / 2) + j) ≠ 0 := by
      have h := hRne (1 * (k + 2 * j) + k)
      rw [hR'] at h
      exact (div_ne_zero_iff.mp h).1
    have hD : (2 * ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (k + j))) ≠ 0 := by
      have : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
      simp [this, hpi]
    rw [hR'] at hga
    have ha' : a (k + 2 * j) = (2 * Real.pi : ℂ)⁻¹ ^ (k + j) *
        ((k + 2 * j).factorial / (2 ^ j * j.factorial)) * eval ηc P *
          (2 * ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (k + j))) /
            Complex.Gamma ((k + (n : ℂ) / 2) + j) := by
      rw [← hga]
      generalize Complex.Gamma ((k + (n : ℂ) / 2) + j) = G at hG ⊢
      field_simp
    have hc2 : (2 * Real.pi * Complex.I * r) ^ (k + 2 * j) =
        (2 * Real.pi * Complex.I * r) ^ k * (-(2 * Real.pi * r) ^ 2) ^ j := by
      rw [pow_add, pow_mul]
      congr 2
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [ha', hc2]
    generalize (Real.pi : ℂ) ^ ((n : ℂ) / 2) = q at hD ⊢
    generalize Complex.Gamma ((k + (n : ℂ) / 2) + j) = G at hG ⊢
    have hf1 : ((k + 2 * j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [inv_pow]
    field_simp
    ring_nf
    rw [show ((-4 : ℂ)) ^ j = (-1) ^ j * 2 ^ (j * 2) by rw [pow_mul', ← mul_pow]; norm_num]
    ring
  have hzero (m : ℕ) (hm : m ∉ Set.range (fun j : ℕ => k + 2 * j)) :
      (2 * Real.pi * Complex.I * r) ^ m / m.factorial * a m = 0 := by
    rw [ha0 m ?_, mul_zero]
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s, hs⟩ := h2
    exact hm ⟨s - k, by simp only; omega⟩
  have hinj : Function.Injective (fun j : ℕ => k + 2 * j) := fun x y h => by
    simp only at h; omega
  have hsum : HasSum (fun m : ℕ => (2 * Real.pi * Complex.I * r) ^ m / m.factorial * a m)
      (2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi * Complex.I * r) ^ k *
        Complex.regularizedHGFun ∅ {k + (n : ℂ) / 2} (-(Real.pi * r) ^ 2) * eval ηc P) := by
    rw [← hinj.hasSum_iff hzero]
    have h0 := (hasSum_regularizedHGFun_empty (k + (n : ℂ) / 2) (-(Real.pi * r) ^ 2)).mul_left
      (2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi * Complex.I * r) ^ k * eval ηc P)
    convert h0 using 1
    · funext j
      exact hval j
    · ring
  exact hser.unique hsum

/-- Radial harmonic Fourier–Bessel reduction with the positive Fourier sign.
Andrews–Askey–Roy, *Special Functions*, Theorem 9.10.3.
For `P ≠ 0` the full-space integrability hypothesis is
equivalent to integrability of `s ↦ s^{n-1} f(s)` on `(0, ∞)`; for `P = 0` both sides vanish. -/
theorem fourierInv_radial_mul_surface_harmonic {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) (f : ℝ → ℂ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    FourierTransform.fourierInv
      (fun x : EuclideanSpace ℝ (Fin n) =>
        f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P) y =
      2 * Real.pi * Complex.I ^ k * (‖y‖ : ℂ) ^ (1 - (n : ℂ) / 2) *
        eval (fun i => (y i / ‖y‖ : ℂ)) P *
        ∫ s : ℝ in Set.Ioi 0, f s *
          Complex.besselJ (k + (n : ℂ) / 2 - 1) (2 * Real.pi * s * ‖y‖) *
          (s : ℂ) ^ ((n : ℂ) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0.ne']⟩ with hη
  set G : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ := fun u s =>
    Complex.exp (2 * Real.pi * Complex.I * ((s * ‖y‖ : ℝ) : ℂ) *
        ((∑ i, u.val i * η.val i : ℝ) : ℂ)) * eval (fun i => (u.val i : ℂ)) P * f s with hG
  set F : EuclideanSpace ℝ (Fin n) → ℂ := fun v =>
    Complex.exp ((↑(2 * Real.pi * inner ℝ v y) * Complex.I)) *
      (f ‖v‖ * eval (fun i => (v i / ‖v‖ : ℂ)) P) with hF
  have hFint : Integrable F := by
    refine hint.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hFG : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      F x = G (homeomorphUnitSphereProd _ x).1 ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    rintro ⟨x, hx⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [hF, hG, hη, homeomorphUnitSphereProd_apply_fst_coe, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum : (‖x‖ * ‖y‖) * ∑ i, (‖x‖⁻¹ * x i) * (‖y‖⁻¹ * y i) = ∑ i, y i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have hE : eval (fun i => (x i : ℂ) / ‖x‖) P =
        eval (fun i => ((‖x‖⁻¹ * x i : ℝ) : ℂ)) P :=
      congrArg (fun v => eval v P) (funext fun i => by push_cast; ring)
    rw [hE, ← hsum]
    generalize (∑ i, ‖x‖⁻¹ * x i * (‖y‖⁻¹ * y i)) = S
    push_cast
    ring_nf
  rw [Real.fourierInv_eq']
  simp only [smul_eq_mul]
  rw [integral_eq_integral_radial_sphere hn1 F G hFG hFint]
  have hEta : eval (fun i => ((η : EuclideanSpace ℝ (Fin n)) i : ℂ)) P =
      eval (fun i => (y i / ‖y‖ : ℂ)) P :=
    congrArg (fun v => eval v P) (funext fun i => by
      simp only [hη, PiLp.smul_apply, smul_eq_mul]; push_cast; ring)
  have hinner (r : ℝ) : ∫ u, G u r ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi * Complex.I * ((r * ‖y‖ : ℝ) : ℂ)) ^ k *
        Complex.regularizedHGFun ∅ {k + (n : ℂ) / 2} (-(Real.pi * ((r * ‖y‖ : ℝ) : ℂ)) ^ 2) *
          eval (fun i => (y i / ‖y‖ : ℂ)) P * f r := by
    simp only [hG]
    rw [integral_mul_const, integral_sphere_exp_mul_harmonic hn hP η, hEta]
  simp only [hinner]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  set w : ℝ := Real.pi * (r * ‖y‖) with hw
  have hw0 : 0 < w := by positivity
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  have hJ : Complex.besselJ (k + (n : ℂ) / 2 - 1) (2 * Real.pi * r * ‖y‖) =
      (w : ℂ) ^ (k + (n : ℂ) / 2 - 1) *
        Complex.regularizedHGFun ∅ {k + (n : ℂ) / 2} (-(Real.pi * ((r * ‖y‖ : ℝ) : ℂ)) ^ 2) := by
    rw [Complex.besselJ, show (2 * (Real.pi : ℂ) * r * ‖y‖) / 2 = (w : ℂ) by
      rw [hw]; push_cast; ring, show (k + (n : ℂ) / 2 - 1 + 1) = k + (n : ℂ) / 2 by ring,
      show (Real.pi * ((r * ‖y‖ : ℝ) : ℂ)) = (w : ℂ) by rw [hw]; push_cast; ring]
    rfl
  have hν : (w : ℂ) ^ (k + (n : ℂ) / 2 - 1) = (w : ℂ) ^ k * (w : ℂ) ^ ((n : ℂ) / 2) / w := by
    rw [Complex.cpow_sub _ _ hwc, Complex.cpow_add _ _ hwc, Complex.cpow_natCast,
      Complex.cpow_one]
  have hw2 : (w : ℂ) ^ ((n : ℂ) / 2) = (Real.pi : ℂ) ^ ((n : ℂ) / 2) *
      ((r : ℂ) ^ ((n : ℂ) / 2) * (‖y‖ : ℂ) ^ ((n : ℂ) / 2)) := by
    rw [hw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr0.le (norm_nonneg _)]
  have hy0c : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hy2 : (‖y‖ : ℂ) ^ (1 - (n : ℂ) / 2) = ‖y‖ / (‖y‖ : ℂ) ^ ((n : ℂ) / 2) := by
    rw [Complex.cpow_sub _ _ hy0c, Complex.cpow_one]
  have hr2 : (r : ℂ) ^ ((n : ℂ) / 2) * (r : ℂ) ^ ((n : ℂ) / 2) = (r : ℂ) ^ n := by
    rw [← Complex.cpow_add _ _ hr0c, add_halves, Complex.cpow_natCast]
  have hrn : ((r ^ (n - 1) : ℝ) : ℂ) = (r : ℂ) ^ n / r := by
    rw [eq_div_iff hr0c, Complex.ofReal_pow, ← pow_succ, Nat.sub_add_cancel hn1]
  have hk : (Real.pi * Complex.I * ((r * ‖y‖ : ℝ) : ℂ)) ^ k = Complex.I ^ k * (w : ℂ) ^ k := by
    rw [hw, ← mul_pow]; push_cast; ring_nf
  have hYne : (‖y‖ : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl hy0c)
  rw [hJ, hν, hw2, hy2, hrn, hk, ← hr2]
  generalize Complex.regularizedHGFun ∅ {k + (n : ℂ) / 2} (-(Real.pi * ((r * ‖y‖ : ℝ) : ℂ)) ^ 2)
    = Φ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hw] at hwc ⊢
  push_cast at hwc ⊢
  field_simp

/-- A homogeneous polynomial of degree `k` is `‖x‖ᵏ` times its value at `x / ‖x‖`. -/
theorem eval_eq_norm_pow_mul_eval_div {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) (x : EuclideanSpace ℝ (Fin n)) :
    eval (fun i => (x i : ℂ)) P = (‖x‖ : ℂ) ^ k * eval (fun i => (x i / ‖x‖ : ℂ)) P := by
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_div, norm_zero,
        zero_pow hk.ne', zero_mul]
      have := hP.eval_smul (0 : ℂ) (fun _ => (0 : ℂ))
      simpa [zero_pow hk.ne'] using this
  · have hx' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    rw [← hP.eval_smul]
    refine congrArg (fun v => eval v P) (funext fun i => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

/-- Solid harmonic Fourier–Bessel reduction. Andrews–Askey–Roy, *Special Functions*,
Theorem 9.10.5. -/
theorem fourierInv_radial_mul_solid_harmonic {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) (f : ℝ → ℂ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      f ‖x‖ * eval (fun i => (x i : ℂ)) P))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    FourierTransform.fourierInv
      (fun x : EuclideanSpace ℝ (Fin n) => f ‖x‖ * eval (fun i => (x i : ℂ)) P) y =
      2 * Real.pi * Complex.I ^ k * (‖y‖ : ℂ) ^ (1 - (n : ℂ) / 2 - k) *
        eval (fun i => (y i : ℂ)) P *
        ∫ s : ℝ in Set.Ioi 0, f s *
          Complex.besselJ (k + (n : ℂ) / 2 - 1) (2 * Real.pi * s * ‖y‖) *
          (s : ℂ) ^ ((n : ℂ) / 2 + k) := by
  have hhom := (mem_harmonicSubmodule_iff.mp hP).1
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => f ‖x‖ * eval (fun i => (x i : ℂ)) P) =
      fun x => (fun s : ℝ => f s * (s : ℂ) ^ k) ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P := by
    funext x
    rw [eval_eq_norm_pow_mul_eval_div hhom x]
    ring
  have hint2 := (congrArg (fun g : EuclideanSpace ℝ (Fin n) → ℂ => Integrable g) hfun).mp hint
  refine (congrArg (fun g : EuclideanSpace ℝ (Fin n) → ℂ => FourierTransform.fourierInv g y)
    hfun).trans ?_
  refine (fourierInv_radial_mul_surface_harmonic hn hP (fun s => f s * (s : ℂ) ^ k)
    hint2 hy).trans ?_
  rw [eval_eq_norm_pow_mul_eval_div hhom y]
  have hy' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  have hpow : (‖y‖ : ℂ) ^ (1 - (n : ℂ) / 2) =
      (‖y‖ : ℂ) ^ (1 - (n : ℂ) / 2 - k) * (‖y‖ : ℂ) ^ k := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy']
    ring_nf
  have hint' : ∫ s : ℝ in Set.Ioi 0, f s * (s : ℂ) ^ k *
        Complex.besselJ (k + (n : ℂ) / 2 - 1) (2 * Real.pi * s * ‖y‖) * (s : ℂ) ^ ((n : ℂ) / 2) =
      ∫ s : ℝ in Set.Ioi 0, f s *
        Complex.besselJ (k + (n : ℂ) / 2 - 1) (2 * Real.pi * s * ‖y‖) *
        (s : ℂ) ^ ((n : ℂ) / 2 + k) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    rw [Complex.cpow_add _ _ hs', Complex.cpow_natCast]
    ring
  rw [hint', hpow]
  ring

/-- The Gaussian times a solid harmonic is a Fourier eigenfunction.
Andrews–Askey–Roy, *Special Functions*, Theorem 9.10.6,
with the positive Fourier sign. -/
theorem fourierInv_gaussian_mul_harmonic {n k : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (y : EuclideanSpace ℝ (Fin n)) :
    FourierTransform.fourierInv (fun x : EuclideanSpace ℝ (Fin n) =>
      (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) * eval (fun i => (x i : ℂ)) P) y =
      Complex.I ^ k * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) *
        eval (fun i => (y i : ℂ)) P := by
  open GaussianHarmonic in
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
      (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) * eval (fun i => (x i : ℂ)) P) =
      ⇑(polyGaussian P) := by
    funext x
    rw [polyGaussian_apply, Complex.ofReal_exp, mul_comm]
    push_cast
    ring_nf
  have hharm := mem_harmonicSubmodule_iff.mp hP
  rw [hfun, ← SchwartzMap.fourierInv_coe,
    GaussianHarmonic.fourierInv_polyGaussian P (P.totalDegree + 1) (by omega) y,
    GaussianHarmonic.heatSum_eq_self_of_laplacian _ _ (by omega) hharm.2]
  have hI : (fun i => Complex.I * (y i : ℂ)) = Complex.I • fun i => (y i : ℂ) := rfl
  rw [hI, hharm.1.eval_smul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The inverse Fourier transform of `e^{-πt‖x‖²} P(x)` for a harmonic `P` of degree `k`
and `t > 0`, from 9.10.6 by dilation. -/
theorem fourierInv_gaussian_scale_mul_harmonic {n k : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    FourierTransform.fourierInv (fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (-Real.pi * t * ‖x‖ ^ 2) * eval (fun i => (x i : ℂ)) P) y =
      ((t ^ (-((n : ℝ) / 2 + k)) : ℝ) : ℂ) * Complex.I ^ k *
        Complex.exp (-Real.pi * ‖y‖ ^ 2 / t) * eval (fun i => (y i : ℂ)) P := by
  have hhom := (mem_harmonicSubmodule_iff.mp hP).1
  set c : ℝ := (Real.sqrt t)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hct : c ^ 2 * t = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have h69 := fourierInv_gaussian_mul_harmonic hP (c • y)
  rw [Real.fourierInv_eq'] at h69 ⊢
  set G : EuclideanSpace ℝ (Fin n) → ℂ := fun v =>
    Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) •
      (Complex.exp (-Real.pi * t * ‖v‖ ^ 2) * eval (fun i => (v i : ℂ)) P) with hG
  have hscale := MeasureTheory.Measure.integral_comp_smul volume G c
  have hGc : (fun u => G (c • u)) = fun u => ((c ^ k : ℝ) : ℂ) •
      (Complex.exp (↑(2 * Real.pi * inner ℝ u (c • y)) * Complex.I) •
        ((Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ) * eval (fun i => (u i : ℂ)) P)) := by
    funext u
    have hPc : eval (fun i => ((c • u) i : ℂ)) P = (c : ℂ) ^ k * eval (fun i => (u i : ℂ)) P := by
      rw [← hhom.eval_smul]
      exact congrArg (fun v => eval v P) (funext fun i => by simp [PiLp.smul_apply])
    simp only [hG, hPc, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, smul_eq_mul, conj_trivial, Complex.ofReal_exp]
    rw [show (-Real.pi * t * ((c * ‖u‖ : ℝ) : ℂ) ^ 2 : ℂ) = ((-Real.pi * ‖u‖ ^ 2 : ℝ) : ℂ) by
      push_cast
      linear_combination (-Real.pi * (‖u‖ : ℂ) ^ 2) * (by exact_mod_cast hct : (c : ℂ) ^ 2 * t = 1)]
    push_cast
    ring_nf
  rw [hGc, integral_smul, h69] at hscale
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hN, abs_of_pos (inv_pos.mpr (pow_pos hc0 n))] at hscale
  have hPc : eval (fun i => ((c • y) i : ℂ)) P = (c : ℂ) ^ k * eval (fun i => (y i : ℂ)) P := by
    rw [← hhom.eval_smul]
    exact congrArg (fun v => eval v P) (funext fun i => by simp [PiLp.smul_apply])
  rw [hPc, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, Complex.real_smul,
    smul_eq_mul] at hscale
  have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc0.ne')
  have hcpow : ((t ^ (-((n : ℝ) / 2 + k)) : ℝ) : ℂ) = (c : ℂ) ^ n * (c : ℂ) ^ (2 * k) := by
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    congr 2
    push_cast
    ring
  have hexp : Complex.exp (-Real.pi * ‖y‖ ^ 2 / t) =
      ((Real.exp (-Real.pi * (c * ‖y‖) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    push_cast
    linear_combination (Real.pi * (‖y‖ : ℂ) ^ 2) * (by exact_mod_cast hct : (c : ℂ) ^ 2 * t = 1)
  rw [hcpow, hexp]
  generalize Real.exp (-Real.pi * (c * ‖y‖) ^ 2) = E at hscale ⊢
  push_cast at hscale ⊢
  field_simp at hscale
  refine hscale.symm.trans ?_
  ring


/-- The scaled Gaussian identity tested against a Schwartz function. -/
theorem integral_gaussian_scale_mul_harmonic_fourierInv {n k : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    {t : ℝ} (ht : 0 < t) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Real.pi * t * ‖x‖ ^ 2) *
        eval (fun i => (x i : ℂ)) P * FourierTransform.fourierInv φ x =
      ((t ^ (-((n : ℝ) / 2 + k)) : ℝ) : ℂ) * Complex.I ^ k *
        ∫ y : EuclideanSpace ℝ (Fin n), Complex.exp (-Real.pi * ((t⁻¹ : ℝ) : ℂ) * ‖y‖ ^ 2) *
          eval (fun i => (y i : ℂ)) P * φ y := by
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by simp; positivity
  set g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin n) => eval (fun i => (x i : ℂ)) P)
    (SchwartzMap.gaussian hb) with hg
  have hgapp (x : EuclideanSpace ℝ (Fin n)) :
      g x = Complex.exp (-Real.pi * t * ‖x‖ ^ 2) * eval (fun i => (x i : ℂ)) P := by
    rw [hg, SchwartzMap.smulLeftCLM_apply_apply (GaussianHarmonic.hasTemperateGrowth_eval P),
      SchwartzMap.gaussian_apply, smul_eq_mul, mul_comm]
    push_cast; ring_nf
  have h := SchwartzMap.integral_fourierInv_mul_eq g φ
  simp only [hgapp] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hfun : ⇑g = fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (-Real.pi * t * ‖x‖ ^ 2) * eval (fun i => (x i : ℂ)) P := funext hgapp
  simp only
  rw [SchwartzMap.fourierInv_coe, hfun, fourierInv_gaussian_scale_mul_harmonic hP ht y]
  push_cast
  ring_nf

/-- The homogeneous harmonic Fourier identity as equality against every Schwartz test
function, hence as tempered distributions. Andrews–Askey–Roy, *Special Functions*,
Corollary 9.10.4. Both tested integrals converge absolutely. -/
theorem integral_homogeneous_harmonic_fourierInv {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    {lam : ℂ} (hlam : 0 < lam.re) (hlam₁ : lam.re < n)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (-lam) *
      eval (fun i => (x i / ‖x‖ : ℂ)) P * FourierTransform.fourierInv φ x) =
      Complex.I ^ k * (Real.pi : ℂ) ^ (lam - (n : ℂ) / 2) *
        Complex.Gamma (((n + k : ℕ) : ℂ) / 2 - lam / 2) /
        Complex.Gamma ((k + lam) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin n), (‖y‖ : ℂ) ^ (lam - n) *
          eval (fun i => (y i / ‖y‖ : ℂ)) P * φ y := by
  have hn1 : 1 ≤ n := by omega
  have hhom := (mem_harmonicSubmodule_iff.mp hP).1
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn1⟩ 1, 0, by
      intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn1⟩) h
      simp at this⟩⟩
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ≠ 0 := by
    simp only [ae_iff, not_not, ofPred_eq_eq_singleton, measure_singleton]
  set a : ℂ := (k + lam) / 2 with ha
  set b : ℂ := (n : ℂ) / 2 + k - a with hb
  have ha0 : 0 < a.re := by simp [ha]; positivity
  have hb0 : 0 < b.re := by simp [hb, ha]; linarith
  set J : ℝ → ℂ := fun u => ∫ y : EuclideanSpace ℝ (Fin n),
    Complex.exp (-Real.pi * u * ‖y‖ ^ 2) * eval (fun i => (y i : ℂ)) P * φ y with hJ
  -- the left side
  have hL : (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (-lam) *
      eval (fun i => (x i / ‖x‖ : ℂ)) P * FourierTransform.fourierInv φ x) =
      (Real.pi : ℂ) ^ a / Complex.Gamma a * (Complex.I ^ k * mellin J b) := by
    have h1 := integral_norm_cpow_mul_eq_integral_gaussian hn1 hhom ha0
      (by simp [ha]; linarith) (FourierTransform.fourierInv φ)
    have hc : (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (-lam) *
        eval (fun i => (x i / ‖x‖ : ℂ)) P * FourierTransform.fourierInv φ x) =
        ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (-(2 * a)) * eval (fun i => (x i : ℂ)) P *
          FourierTransform.fourierInv φ x := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only
      rw [norm_cpow_mul_eval_div_norm hhom hx]
      congr 3
      rw [ha]; ring
    rw [hc, h1]
    congr 1
    rw [show b = -(a - (n : ℂ) / 2 - k) by rw [hb]; ring, ← mellin_comp_inv, mellin,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [hJ, smul_eq_mul]
    rw [integral_gaussian_scale_mul_harmonic_fourierInv hP ht,
      Complex.ofReal_cpow (le_of_lt ht)]
    push_cast
    rw [show a - (n : ℂ) / 2 - k - 1 = (a - 1) + -((n : ℂ) / 2 + k) by ring,
      Complex.cpow_add _ _ ht0]
    ring
  -- the right side
  have hR : (∫ y : EuclideanSpace ℝ (Fin n), (‖y‖ : ℂ) ^ (lam - n) *
      eval (fun i => (y i / ‖y‖ : ℂ)) P * φ y) =
      (Real.pi : ℂ) ^ b / Complex.Gamma b * mellin J b := by
    have h1 := integral_norm_cpow_mul_eq_integral_gaussian hn1 hhom hb0
      (by simp [hb, ha]; linarith) φ
    have hc : (∫ y : EuclideanSpace ℝ (Fin n), (‖y‖ : ℂ) ^ (lam - n) *
        eval (fun i => (y i / ‖y‖ : ℂ)) P * φ y) =
        ∫ y : EuclideanSpace ℝ (Fin n), (‖y‖ : ℂ) ^ (-(2 * b)) *
          eval (fun i => (y i : ℂ)) P * φ y := by
      refine integral_congr_ae (hae.mono fun y hy => ?_)
      simp only
      rw [norm_cpow_mul_eval_div_norm hhom hy]
      congr 3
      rw [hb, ha]; ring
    rw [hc, h1]
    rfl
  rw [hL, hR]
  have hGb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb0
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hab : (Real.pi : ℂ) ^ a = (Real.pi : ℂ) ^ (lam - (n : ℂ) / 2) * (Real.pi : ℂ) ^ b := by
    rw [← Complex.cpow_add _ _ hpi, hb, ha]
    ring_nf
  rw [hab, show (((n + k : ℕ) : ℂ) / 2 - lam / 2) = b by rw [hb, ha]; push_cast; ring]
  field_simp


/-- The zero-frequency value of the radial surface-harmonic transform, without an
integrability hypothesis (both sides are then the junk value `0` of the Bochner integral).
Stronger than Andrews–Askey–Roy, *Special Functions*, Theorems 9.10.3–9.10.5, which assume
the integrability of `f(‖x‖) P(x/‖x‖)`. -/
theorem fourierInv_radial_mul_surface_harmonic_zero' {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) (f : ℝ → ℂ) :
    FourierTransform.fourierInv
      (fun x : EuclideanSpace ℝ (Fin n) =>
        f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P) 0 =
      if k = 0 then
        2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) / Complex.Gamma ((n : ℂ) / 2) *
          eval (fun _ => (0 : ℂ)) P *
          ∫ s : ℝ in Set.Ioi 0, f s * (s : ℂ) ^ ((n : ℂ) - 1)
      else 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [Real.fourierInv_eq]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) => f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P) =
      fun x => f ‖x‖ * (fun y : EuclideanSpace ℝ (Fin n) => eval (fun i => (y i : ℂ)) P)
        (‖x‖⁻¹ • x) := by
    funext x
    refine congrArg (fun v => f ‖x‖ * eval v P) (funext fun i => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  refine ((congrArg (fun g => ∫ x, g x) hcongr).trans
    (integral_radial_mul_angular hn1 f fun y => eval (fun i => (y i : ℂ)) P)).trans ?_
  split_ifs with hk
  · subst hk
    have hPC : P = C (P.coeff 0) := by
      by_cases h0 : P = 0
      · simp [h0]
      · exact totalDegree_eq_zero_iff_eq_C.mp ((mem_harmonicSubmodule_iff.mp hP).1.totalDegree h0)
    have hrad : ∫ r in Set.Ioi (0 : ℝ), ((r ^ (n - 1) : ℝ) : ℂ) * f r =
        ∫ s in Set.Ioi (0 : ℝ), f s * (s : ℂ) ^ ((n : ℂ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [show (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) by push_cast [Nat.cast_sub hn1]; ring,
        Complex.cpow_natCast]
      push_cast
      ring
    rw [hrad, hPC]
    simp only [eval_C, integral_const, Complex.real_smul, toSphere_real_univ_euclidean hn1]
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    ring
  · rw [integral_sphere_eval_of_mem_harmonicSubmodule hk hP, zero_mul]

/-- The zero-frequency value of the radial surface-harmonic transform.
Andrews–Askey–Roy, *Special Functions*, Theorems 9.10.3–9.10.5.
It is zero in positive harmonic degree;
in degree zero it is the radial mass times the constant harmonic. -/
theorem fourierInv_radial_mul_surface_harmonic_zero {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) (f : ℝ → ℂ)
    (_hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P)) :
    FourierTransform.fourierInv
      (fun x : EuclideanSpace ℝ (Fin n) =>
        f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P) 0 =
      if k = 0 then
        2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) / Complex.Gamma ((n : ℂ) / 2) *
          eval (fun _ => (0 : ℂ)) P *
          ∫ s : ℝ in Set.Ioi 0, f s * (s : ℂ) ^ ((n : ℂ) - 1)
      else 0 :=
  fourierInv_radial_mul_surface_harmonic_zero' hn hP f

end DLMF.SphericalHarmonics
