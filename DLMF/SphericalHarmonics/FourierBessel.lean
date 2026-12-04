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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.MvPolynomial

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
theorem isHarmonicHomogeneous_reCoeffPolynomial {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℂ k) :
    IsHarmonicHomogeneous k (reCoeffPolynomial P) := by
  refine ⟨fun m hm => (mem_harmonicSubmodule_iff.mp hP).1 fun h => hm ?_, ?_⟩
  · rw [coeff_reCoeffPolynomial, h, Complex.zero_re]
  have hmap (R : MvPolynomial (Fin n) ℝ) : map Complex.ofRealHom (laplacianEuclidean R) =
      ∑ i, pderiv i (pderiv i (map Complex.ofRealHom R)) := by
    simp [laplacianEuclidean, map_sum, pderiv_map]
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
theorem integral_sphere_eval_of_isHarmonicHomogeneous {n k : ℕ} (hk : k ≠ 0)
    {R : MvPolynomial (Fin n) ℝ} (hR : IsHarmonicHomogeneous k R) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (eval (fun i => u.val i) R : ℂ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have h1 : IsHarmonicHomogeneous 0 (1 : MvPolynomial (Fin n) ℝ) :=
    ⟨isHomogeneous_one _ _, by simp [laplacianEuclidean]⟩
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
  rw [integral_sphere_eval_of_isHarmonicHomogeneous hk
      (isHarmonicHomogeneous_reCoeffPolynomial hP),
    integral_sphere_eval_of_isHarmonicHomogeneous hk
      (isHarmonicHomogeneous_reCoeffPolynomial hP'), mul_zero, add_zero]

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
  sorry

/-- Radial harmonic Fourier–Bessel reduction with the positive Fourier sign.
Andrews–Askey–Roy, *Special Functions*, Theorem 9.10.3.
For `P ≠ 0` the full-space integrability hypothesis is
equivalent to integrability of `s ↦ s^{n-1} f(s)` on `(0, ∞)`; for `P = 0` both sides vanish. -/
theorem fourierInv_radial_mul_surface_harmonic {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (f : ℝ → ℂ) (hf : Measurable f)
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
  sorry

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
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (f : ℝ → ℂ) (hf : Measurable f)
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
    (hf.mul (by fun_prop)) hint2 hy).trans ?_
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
theorem fourierInv_gaussian_mul_harmonic {n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (y : EuclideanSpace ℝ (Fin n)) :
    FourierTransform.fourierInv (fun x : EuclideanSpace ℝ (Fin n) =>
      (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) * eval (fun i => (x i : ℂ)) P) y =
      Complex.I ^ k * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) *
        eval (fun i => (y i : ℂ)) P := by
  sorry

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
  sorry


/-- The zero-frequency value of the radial surface-harmonic transform.
Andrews–Askey–Roy, *Special Functions*, Theorems 9.10.3–9.10.5.
It is zero in positive harmonic degree;
in degree zero it is the radial mass times the constant harmonic. -/
theorem fourierInv_radial_mul_surface_harmonic_zero {n k : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ harmonicSubmodule (Fin n) ℂ k)
    (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P)) :
    FourierTransform.fourierInv
      (fun x : EuclideanSpace ℝ (Fin n) =>
        f ‖x‖ * eval (fun i => (x i / ‖x‖ : ℂ)) P) 0 =
      if k = 0 then
        2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) / Complex.Gamma ((n : ℂ) / 2) *
          eval (fun _ => (0 : ℂ)) P *
          ∫ s : ℝ in Set.Ioi 0, f s * (s : ℂ) ^ ((n : ℂ) - 1)
      else 0 := by
  -- `hf` and `hint` are not needed: polar coordinates factor the Bochner integral of the
  -- product unconditionally, and both sides are the junk value `0` without integrability.
  clear hf hint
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

end DLMF.SphericalHarmonics
