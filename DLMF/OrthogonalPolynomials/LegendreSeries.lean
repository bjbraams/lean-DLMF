/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Legendre
public import DLMF.Bessel.Basic.Definitions
import DLMF.OrthogonalPolynomials.LegendreHilb
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import DLMF.OrthogonalPolynomials.JacobiDiscriminant
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Probability.Moments.VanishingMoments
import DLMFMathlib.Analysis.SpecialFunctions.ExponentialSeries
import DLMF.Bessel.SphericalSeriesTools
import DLMF.Bessel.Basic.Equation
import DLMF.OrthogonalPolynomials.Integrals.DoubleLaplaceAndGaussian
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.LegendreSingular
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Bessel.RealCylinderBounds
import DLMFMathlib.Analysis.Asymptotics.FourierEndpointIntegrableDerivative
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hilb and Fourier–Legendre expansions

Temme, *Special Functions* (1996), §§6.8.4–6.9, pp. 158–164,
synopses TEM-06-13–TEM-06-16. The least-squares statements retain the full
`L²` domain, and angular asymptotic bounds specify their uniformity sets.
Finite orthogonal sums give the exact error identity and the infinite Bessel bound.
The degree-graded complex Jacobi polynomial sequence spans each bounded-degree space,
so positive Legendre squared norms characterize the unique best polynomial approximation.
Repeated integration by parts gives the coefficient formula with actual one-sided endpoint
derivatives. Mathlib's polynomial divisibility API supplies all vanishing endpoint jets,
and TauCeti's `Polynomial.iteratedDeriv` identifies ordinary and polynomial derivatives.
TauCeti's vanishing-moment theorem gives coefficient uniqueness on the full `L²` domain.
The Christoffel–Darboux kernel also gives pointwise convergence under the weighted
integrability and one-sided local bounds of Dirichlet convergence.
Summable coefficient norms give uniform convergence for continuous data. Factorial
coefficient bounds and the spherical-Bessel Fourier bridge yield the uniform plane-wave
expansion, including zero frequency.
-/

public noncomputable section
open Complex MeasureTheory Filter Finset Polynomial Set DLMF.Hypergeometric
open DLMF.Bessel DLMF.Bessel.SphericalSeries
open scoped ComplexConjugate Topology Real Nat
namespace DLMF.OrthogonalPolynomials

/-- The removable Hilb amplitude at the pole, Temme §6.8.4. -/
@[expose]
def Real.legendreHilbAmplitude (θ : ℝ) : ℝ :=
  if θ = 0 then 1 else Real.sqrt (θ / Real.sin θ)

/-- The amplitude formula with its limiting value, Temme §6.8.4. -/
theorem Real.legendreHilbAmplitude_def (θ : ℝ) : Real.legendreHilbAmplitude θ =
    if θ = 0 then 1 else Real.sqrt (θ / Real.sin θ) := rfl

/-- Uniform Hilb approximation including the removable endpoint,
Temme §6.8.4. -/
theorem legendrePolynomialP_hilb_uniform {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi - δ),
        ‖legendrePolynomialP n (Real.cos θ) -
          Real.legendreHilbAmplitude θ * Complex.besselJ 0 (((n : ℝ) + 1 / 2) * θ)‖ ≤
            C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hT : 0 ≤ Real.pi - δ := sub_nonneg.mpr hδπ.le
  have hTπ : Real.pi - δ < Real.pi := sub_lt_self _ hδ
  obtain ⟨K, hK, hbound⟩ := legendrePolynomialP_hilb_weighted_uniform hT hTπ
  obtain ⟨c, hc, hsin⟩ := Real.exists_pos_mul_le_sin hTπ
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨K / Real.sqrt c, div_pos hK hsc, 1, le_rfl, fun n hn θ hθ => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp [Real.legendreHilbAmplitude_def, legendrePolynomialP, jacobiPolynomialP_one,
      DLMF.Bessel.besselJ_zero_zero, hf]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ.2.trans_lt hTπ)
  have hss : 0 < Real.sqrt (Real.sin θ) := Real.sqrt_pos.mpr hs
  have hsθ : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hlower : Real.sqrt c * Real.sqrt θ ≤ Real.sqrt (Real.sin θ) := by
    simpa only [Real.sqrt_mul hc.le] using Real.sqrt_le_sqrt (hsin θ hθ)
  have hratio : θ / Real.sqrt (Real.sin θ) ≤ Real.sqrt θ / Real.sqrt c := by
    apply (div_le_div_iff₀ hss hsc).2
    calc θ * Real.sqrt c = Real.sqrt θ * (Real.sqrt c * Real.sqrt θ) := by
          linear_combination -(Real.sqrt c) * (Real.mul_self_sqrt hθ0.le)
      _ ≤ Real.sqrt θ * Real.sqrt (Real.sin θ) := mul_le_mul_of_nonneg_left hlower hsθ
  have hden : (n : ℝ) * Real.sqrt (n : ℝ) ≤
      ((n : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 2) := by
    gcongr <;> linarith
  have he := (hbound n hn θ hθ).trans
    (div_le_div_of_nonneg_left (mul_nonneg hK.le hθ0.le) (mul_pos hn0 hsn) hden)
  have hnorm : Real.sqrt (Real.sin θ) *
      ‖legendrePolynomialP n (Real.cos θ) -
        Real.legendreHilbAmplitude θ * besselJ 0 (((n : ℝ) + 1 / 2) * θ)‖ =
      ‖(Real.sqrt (Real.sin θ) : ℂ) * legendrePolynomialP n (Real.cos θ) -
        (Real.sqrt θ : ℂ) * besselJ 0 ((((n : ℝ) + 1 / 2) * θ : ℝ) : ℂ)‖ := by
    have hnrm : ‖(Real.sqrt (Real.sin θ) : ℂ)‖ = Real.sqrt (Real.sin θ) := by
      rw [norm_real, Real.norm_of_nonneg hss.le]
    have hss0 : (Real.sqrt (Real.sin θ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hss.ne'
    calc Real.sqrt (Real.sin θ) *
        ‖legendrePolynomialP n (Real.cos θ) -
          Real.legendreHilbAmplitude θ * besselJ 0 (((n : ℝ) + 1 / 2) * θ)‖ =
        ‖(Real.sqrt (Real.sin θ) : ℂ) * (legendrePolynomialP n (Real.cos θ) -
          Real.legendreHilbAmplitude θ * besselJ 0 (((n : ℝ) + 1 / 2) * θ))‖ := by
          rw [norm_mul, hnrm]
      _ = _ := by
        congr 1
        rw [Real.legendreHilbAmplitude_def, ite_eq_right hθ0.ne', Real.sqrt_div hθ0.le]
        push_cast
        field_simp
  have he' : ‖legendrePolynomialP n (Real.cos θ) -
      Real.legendreHilbAmplitude θ * besselJ 0 (((n : ℝ) + 1 / 2) * θ)‖ ≤
      (K * θ / ((n : ℝ) * Real.sqrt (n : ℝ))) / Real.sqrt (Real.sin θ) := by
    apply (le_div_iff₀ hss).2
    rw [mul_comm, hnorm]
    exact he
  have hpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.rpow_neg hn0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hn0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  calc ‖legendrePolynomialP n (Real.cos θ) -
      Real.legendreHilbAmplitude θ * besselJ 0 (((n : ℝ) + 1 / 2) * θ)‖ ≤
      K / ((n : ℝ) * Real.sqrt (n : ℝ)) * (θ / Real.sqrt (Real.sin θ)) := by
        convert he' using 1; ring
    _ ≤ K / ((n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt θ / Real.sqrt c) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by rw [hpow]; ring

/-- The exact least-squares error for any square-integrable function,
Temme (6.58)–(6.62). -/
theorem integral_norm_sub_sum_legendrePolynomialP_sq_of_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) (a : ℕ → ℂ) (N : ℕ) :
    (∫ x : ℝ in (-1 : ℝ)..1,
      ‖f x - ∑ n ∈ range N, a n * legendrePolynomialP n x‖ ^ 2) =
      (∫ x : ℝ in (-1 : ℝ)..1, ‖f x‖ ^ 2) -
      (∑ n ∈ range N, 2 / (2 * (n : ℝ) + 1) * ‖legendreCoeff f n‖ ^ 2) +
      ∑ n ∈ range N, 2 / (2 * (n : ℝ) + 1) * ‖a n - legendreCoeff f n‖ ^ 2 := by
  exact integral_norm_sub_sum_legendrePolynomialP_sq_finset hf a (Finset.range N)

/-- Bessel's infinite inequality on the full `L²` domain,
Temme (6.62). -/
theorem summable_legendreCoeff_sq_of_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    Summable (fun n : ℕ => 2 / (2 * (n : ℝ) + 1) * ‖legendreCoeff f n‖ ^ 2) ∧
      (∑' n : ℕ, 2 / (2 * (n : ℝ) + 1) * ‖legendreCoeff f n‖ ^ 2) ≤
        ∫ x : ℝ in (-1 : ℝ)..1, ‖f x‖ ^ 2 := by
  have hbound (s : Finset ℕ) :
      (∑ n ∈ s, 2 / (2 * (n : ℝ) + 1) * ‖legendreCoeff f n‖ ^ 2) ≤
        ∫ x : ℝ in (-1 : ℝ)..1, ‖f x‖ ^ 2 := by
    have he := integral_norm_sub_sum_legendrePolynomialP_sq_finset hf (legendreCoeff f) s
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero] at he
    have hzero : 0 ≤ ∫ x : ℝ in (-1 : ℝ)..1,
        ‖f x - ∑ n ∈ s, legendreCoeff f n * legendrePolynomialP n x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by positivity)
    linarith
  have hn : 0 ≤ (fun n : ℕ => 2 / (2 * (n : ℝ) + 1) * ‖legendreCoeff f n‖ ^ 2) :=
    fun n => by positivity
  exact ⟨summable_of_sum_le hn hbound, Real.tsum_le_of_sum_le hn hbound⟩

namespace LegendreConvergence

/-! The angular Hilb estimate gives a bound uniform in both angle and degree. Together with
Laplace–Heine and Riemann–Lebesgue it controls the rescaled Legendre coefficients. -/

/-- Scaled Legendre polynomial in angular coordinates. -/
private def angularPolynomial (n : ℕ) (θ : ℝ) : ℂ :=
  (Real.sqrt n : ℂ) * (Real.sqrt (Real.sin θ) : ℂ) * legendrePolynomialP n (Real.cos θ)

/-- Reflection about π/2 preserves the angular norm. -/
private theorem norm_angularPolynomial_pi_sub (n : ℕ) (θ : ℝ) :
    ‖angularPolynomial n (π - θ)‖ = ‖angularPolynomial n θ‖ := by
  unfold angularPolynomial
  rw [Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg]
  simp only [legendrePolynomialP]
  rw [jacobi_reflection (by norm_num) (by norm_num)]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Uniform interior bound for the scaled Legendre factors. -/
private theorem exists_norm_angularPolynomial_le :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ θ ∈ Ioo (0 : ℝ) π, ‖angularPolynomial n θ‖ ≤ B := by
  obtain ⟨C, hC, hHilb⟩ := legendrePolynomialP_hilb_weighted_uniform
    (T := π / 2) (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨M, hM, hMbound⟩ := DLMF.Bessel.exists_pos_sqrt_mul_norm_besselJ_besselY_zero_le
  have hleft (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) :
      ‖angularPolynomial n θ‖ ≤ M + C * (π / 2) := by
    let a : ℝ := n + 1 / 2
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have ha : 1 ≤ a := by unfold a; linarith
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    have hs : Real.sqrt (n : ℝ) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by unfold a; linarith)
    set P := (Real.sqrt (Real.sin θ) : ℂ) * legendrePolynomialP n (Real.cos θ)
    set J := (Real.sqrt θ : ℂ) * Complex.besselJ 0 ((a * θ : ℝ) : ℂ)
    have herror : Real.sqrt (n : ℝ) * ‖P - J‖ ≤ C * (π / 2) := by
      calc
        _ ≤ Real.sqrt a * (C * θ / (a * Real.sqrt a)) :=
          mul_le_mul hs (hHilb n hn θ hθ) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = C * θ / a := by field_simp [ha0.ne', (Real.sqrt_pos.mpr ha0).ne']
        _ ≤ C * (π / 2) := by
          apply (div_le_iff₀ ha0).mpr
          exact (mul_le_mul_of_nonneg_left hθ.2 hC.le).trans
            (le_mul_of_one_le_right (by positivity) ha)
    have hJ : Real.sqrt (n : ℝ) * ‖J‖ ≤ M := by
      rw [show J = (Real.sqrt θ : ℂ) * Complex.besselJ 0 ((a * θ : ℝ) : ℂ) from rfl,
        norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt a * (Real.sqrt θ * ‖Complex.besselJ 0 ((a * θ : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc, ← Real.sqrt_mul ha0.le]
          exact (hMbound _ (mul_nonneg ha0.le hθ.1)).1
    have hP : ‖P‖ ≤ ‖P - J‖ + ‖J‖ := by
      simpa only [sub_add_cancel] using norm_add_le (P - J) J
    calc
      ‖angularPolynomial n θ‖ = Real.sqrt (n : ℝ) * ‖P‖ := by
        rw [angularPolynomial, mul_assoc, norm_mul, norm_real, Real.norm_of_nonneg
          (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt (n : ℝ) * (‖P - J‖ + ‖J‖) :=
        mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [mul_add]; linarith only [herror, hJ]
  have hB : 0 < M + C * (π / 2) := by positivity
  refine ⟨_, hB, fun n θ hθ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [angularPolynomial, Nat.cast_zero, Real.sqrt_zero, ofReal_zero, zero_mul,
      norm_zero] using hB.le
  rcases le_or_gt θ (π / 2) with h | h
  · exact hleft n hn θ ⟨hθ.1.le, h⟩
  rw [← norm_angularPolynomial_pi_sub]
  exact hleft n hn (π - θ) ⟨by linarith [hθ.2], by linarith⟩

/-- Oscillatory phase in the Legendre asymptotics. -/
private def angularPhase (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + 1 / 2) * θ - π / 4

/-- The angular approximation error tends to zero. -/
private theorem angularPolynomial_error {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun n : ℕ => angularPolynomial n θ -
      (Real.sqrt (2 / π) * Real.cos (angularPhase n θ) : ℝ)) atTop (𝓝 0) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have he : Real.sqrt (Real.sin θ) * Real.sqrt (2 / (π * Real.sin θ)) =
      Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hs.le]
    congr 1
    field_simp [hs.ne', Real.pi_ne_zero]
  have h := (tendsto_sqrt_mul_legendrePolynomialP_cos hθ.1 hθ.2).const_mul
    (Real.sqrt (Real.sin θ) : ℂ)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  unfold angularPolynomial angularPhase
  rw [mul_sub, ← ofReal_mul, ← mul_assoc (Real.sqrt (Real.sin θ)), he]
  ring

/-- Endpoint singular weight for Legendre integrability. -/
private def endpointWeight (t : ℝ) : ℝ := (1 - t ^ 2) ^ (-(1 / 4 : ℝ))

/-- Cosine substitution expresses the endpoint weight through sine. -/
private theorem endpointWeight_cos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    endpointWeight (Real.cos θ) = (Real.sqrt (Real.sin θ))⁻¹ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [endpointWeight, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
    linarith [Real.sin_sq_add_cos_sq θ]]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, show
      ((2 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]

/-- Amplitude after cosine substitution. -/
private def angularAmplitude (g : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (Real.sqrt (Real.sin θ) : ℂ) * g (Real.cos θ)

/-- Weighted integrability implies angular integrability. -/
private theorem integrableOn_angularAmplitude {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hg : IntegrableOn (fun t => ‖g t‖ * endpointWeight t) (Ioo (-1 : ℝ) 1)) :
    IntegrableOn (angularAmplitude g) (Ioo (0 : ℝ) π) := by
  have hg' : IntegrableOn (fun t => (endpointWeight t : ℂ) * g t) (Ioo (-1 : ℝ) 1) := by
    have hweight : Measurable endpointWeight := by unfold endpointWeight; fun_prop
    refine hg.mono' (hweight.complex_ofReal.aestronglyMeasurable.mul hgm) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))]
      with t ht
    have ht' : 0 ≤ endpointWeight t := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht', mul_comm]
  have hcos := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := Real.cos) (f' := fun θ => -Real.sin θ) (s := Ioo 0 π)
    measurableSet_Ioo (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    Real.cosPartialHomeomorph.injOn (fun t => (endpointWeight t : ℂ) * g t)
  have he : Real.cos '' Ioo (0 : ℝ) π = Ioo (-1 : ℝ) 1 :=
    Real.cosPartialHomeomorph.image_source_eq_target
  rw [he] at hcos
  refine (hcos.mp hg').congr_fun ?_ measurableSet_Ioo
  intro t ht
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  dsimp only
  rw [abs_neg, abs_of_pos hs, endpointWeight_cos ht, Complex.real_smul, ofReal_inv, ← mul_assoc]
  unfold angularAmplitude
  have hsqrt : (Real.sqrt (Real.sin t) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  rw [show (Real.sin t : ℂ) = (Real.sqrt (Real.sin t) : ℂ) * Real.sqrt (Real.sin t) by
    rw [← ofReal_mul, Real.mul_self_sqrt hs.le]]
  field_simp [hsqrt]

/-- The scaled angular polynomial is continuous. -/
private theorem continuous_angularPolynomial (n : ℕ) :
    Continuous (angularPolynomial n) := by
  have hs : Continuous (fun t => (Real.sqrt (Real.sin t) : ℂ)) :=
    continuous_ofReal.comp Real.continuous_sin.sqrt
  exact (hs.const_mul _).mul ((continuous_legendrePolynomialP_ofReal n).comp Real.continuous_cos)

/-- Cosine substitution converts the angular integral to a Legendre coefficient. -/
private theorem integral_angularPolynomial_mul_amplitude (n : ℕ) (g : ℝ → ℂ) :
    (∫ θ in Ioo (0 : ℝ) π, angularPolynomial n θ * angularAmplitude g θ) =
      (Real.sqrt n : ℂ) * ∫ t : ℝ in (-1)..1, g t * legendrePolynomialP n t := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  have hcos : Real.cos '' Ioo (0 : ℝ) π = Ioo (-1 : ℝ) 1 :=
    Real.cosPartialHomeomorph.image_source_eq_target
  rw [← hcos, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ) (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    Real.cosPartialHomeomorph.injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  simp only [angularPolynomial, angularAmplitude, abs_neg, abs_of_pos hsin, Complex.real_smul]
  rw [show (Real.sin θ : ℂ) = (Real.sqrt (Real.sin θ) : ℂ) * Real.sqrt (Real.sin θ) by
    rw [← ofReal_mul, Real.mul_self_sqrt hsin.le]]
  ring

/-- Oscillatory angular integrals decay for integrable amplitudes. -/
private theorem tendsto_integral_angularPhase_mul {A : ℝ → ℂ}
    (hA : IntegrableOn A (Ioo (0 : ℝ) π)) :
    Tendsto (fun n : ℕ => ∫ θ in Ioo (0 : ℝ) π, (Real.cos (angularPhase n θ) : ℂ) * A θ)
      atTop (𝓝 0) := by
  let c : ℂ := exp (-(π / 4 : ℝ) * I)
  let d : ℂ := exp ((π / 4 : ℝ) * I)
  let P (n : ℕ) (θ : ℝ) : ℂ := exp (I * ((n : ℂ) + 1 / 2) * θ) * (c * A θ)
  let Q (n : ℕ) (θ : ℝ) : ℂ := exp (-(I * ((n : ℂ) + 1 / 2) * θ)) * (d * A θ)
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hP : Tendsto (fun n => ∫ θ in Ioo (0 : ℝ) π, P n θ) atTop (𝓝 0) := by
    simpa only [P, Function.comp_def, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, ofReal_add, ofReal_natCast, ofReal_div, ofReal_one,
      ofReal_ofNat] using ((Asymptotics.tendsto_integral_exp_mul_Ioc Real.pi_pos.le
        (fun θ => c * A θ)).comp hc)
  have hQ : Tendsto (fun n => ∫ θ in Ioo (0 : ℝ) π, Q n θ) atTop (𝓝 0) := by
    have h := (continuous_conj.tendsto (0 : ℂ)).comp
      ((Asymptotics.tendsto_integral_exp_mul_Ioc Real.pi_pos.le (fun θ => conj (d * A θ))).comp hc)
    simp only [map_zero, Function.comp_def, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, ← integral_conj] at h
    refine h.congr fun n => setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    simp only [Q, map_mul, ← exp_conj, conj_I, ofReal_add, map_add, map_div₀, map_natCast,
      map_one, map_ofNat, conj_ofReal, conj_conj, neg_mul, ofReal_natCast, ofReal_div,
      ofReal_one, ofReal_ofNat]
  have hPi (n : ℕ) : IntegrableOn (P n) (Ioo (0 : ℝ) π) := by
    apply (hA.const_mul c).bdd_mul
      (c := 1) (by fun_prop)
    exact Eventually.of_forall fun t => by
      rw [show I * ((n : ℂ) + 1 / 2) * t = (((n : ℝ) + 1 / 2) * t : ℝ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
  have hQi (n : ℕ) : IntegrableOn (Q n) (Ioo (0 : ℝ) π) := by
    apply (hA.const_mul d).bdd_mul
      (c := 1) (by fun_prop)
    exact Eventually.of_forall fun t => by
      rw [show -(I * ((n : ℂ) + 1 / 2) * t) = (-(((n : ℝ) + 1 / 2) * t) : ℝ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
  have h := (hP.add hQ).const_mul (1 / 2 : ℂ)
  simp only [add_zero, mul_zero] at h
  refine h.congr fun n => ?_
  rw [← integral_add (hPi n) (hQi n), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [P, Q, c, d, ← mul_assoc, ← exp_add, ofReal_cos, cos]
  rw [show I * ((n : ℂ) + 1 / 2) * θ + -(π / 4 : ℝ) * I =
      angularPhase n θ * I by unfold angularPhase; push_cast; ring,
    show -(I * ((n : ℂ) + 1 / 2) * θ) + (π / 4 : ℝ) * I =
      -(angularPhase n θ * I) by unfold angularPhase; push_cast; ring]
  ring_nf

/-- The scaled angular integral tends to zero. -/
private theorem tendsto_angular_integral {A : ℝ → ℂ} (hA : IntegrableOn A (Ioo (0 : ℝ) π)) :
    Tendsto (fun n : ℕ => ∫ θ in Ioo (0 : ℝ) π, angularPolynomial n θ * A θ) atTop (𝓝 0) := by
  let c : ℝ := Real.sqrt (2 / π)
  let Q (n : ℕ) (θ : ℝ) : ℂ := (c * Real.cos (angularPhase n θ) : ℝ)
  let E (n : ℕ) (θ : ℝ) : ℂ := angularPolynomial n θ - Q n θ
  obtain ⟨B, hB, hbound⟩ := exists_norm_angularPolynomial_le
  have hQc (n : ℕ) : Continuous (Q n) := by unfold Q angularPhase; fun_prop
  have hEc (n : ℕ) : Continuous (E n) := (continuous_angularPolynomial n).sub (hQc n)
  have hQnorm (n : ℕ) (θ : ℝ) : ‖Q n θ‖ ≤ c := by
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    simp only [Q, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
  have hEnorm (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) π) : ‖E n θ‖ ≤ B + c :=
    (norm_sub_le _ _).trans (add_le_add (hbound n θ hθ) (hQnorm n θ))
  have hEint (n : ℕ) : IntegrableOn (fun θ => E n θ * A θ) (Ioo (0 : ℝ) π) :=
    hA.bdd_mul (hEc n).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono (hEnorm n))
  have hQint (n : ℕ) : IntegrableOn (fun θ => Q n θ * A θ) (Ioo (0 : ℝ) π) :=
    hA.bdd_mul (hQc n).aestronglyMeasurable (Eventually.of_forall (hQnorm n))
  have hE : Tendsto (fun n : ℕ => ∫ θ in Ioo (0 : ℝ) π, E n θ * A θ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun θ => (B + c) * ‖A θ‖)
      (fun n => (hEint n).aestronglyMeasurable) (hA.norm.const_mul (B + c)) (f := fun _ => 0)
      (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hEnorm n θ hθ) (norm_nonneg _))
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by
        simpa only [zero_mul] using (angularPolynomial_error hθ).mul_const (A θ))
    simpa only [integral_zero] using hlim
  have hQ : Tendsto (fun n => ∫ θ in Ioo (0 : ℝ) π, Q n θ * A θ) atTop (𝓝 0) := by
    refine ((tendsto_integral_angularPhase_mul hA).const_mul (c : ℂ)).congr' ?_ |>.trans
      (by rw [mul_zero])
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [← integral_const_mul]
      simp only [Q, ofReal_mul, mul_assoc]
  have h := hE.add hQ
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← integral_add (hEint n) (hQint n)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [E, sub_mul, sub_add_cancel]

/-- Square-root weighted Legendre coefficients vanish at infinity. -/
private theorem tendsto_sqrt_mul_integral_legendre {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume (-1) 1)
    (hw : IntervalIntegrable (fun t => ‖g t‖ * endpointWeight t) volume (-1) 1) :
    Tendsto (fun n : ℕ => (Real.sqrt n : ℂ) *
      ∫ t : ℝ in (-1)..1, g t * legendrePolynomialP n t) atTop (𝓝 0) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hg hw
  exact (tendsto_angular_integral (integrableOn_angularAmplitude hg.aestronglyMeasurable hw)).congr
    fun n => integral_angularPolynomial_mul_amplitude n g

/-- The endpoint weight is interval integrable. -/
private theorem intervalIntegrable_endpointWeight :
    IntervalIntegrable endpointWeight volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have he : Real.cos '' Ioo (0 : ℝ) π = Ioo (-1 : ℝ) 1 :=
    Real.cosPartialHomeomorph.image_source_eq_target
  rw [← he, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ) (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    Real.cosPartialHomeomorph.injOn]
  refine ((Real.continuous_sin.sqrt.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
    ?_ measurableSet_Ioo
  intro t ht
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  simp only [abs_neg, abs_of_pos hs, endpointWeight_cos ht, smul_eq_mul]
  have hroot : Real.sqrt (Real.sin t) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hroot]
  exact Real.sq_sqrt hs.le

/-- Pointwise norm estimate for angular Legendre factors. -/
private theorem angularPolynomial_norm_le {B θ : ℝ}
    (hB : ∀ n : ℕ, ∀ θ ∈ Ioo (0 : ℝ) π, ‖angularPolynomial n θ‖ ≤ B)
    (hθ : θ ∈ Ioo (0 : ℝ) π) (n : ℕ) :
    Real.sqrt (n : ℝ) * ‖legendrePolynomialP n (Real.cos θ)‖ ≤ B / Real.sqrt (Real.sin θ) := by
  have h := hB n θ hθ
  simp only [angularPolynomial, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))).mpr
  calc _ = _ := by ring
       _ ≤ B := h

/-- Legendre polynomials tend to zero at interior points. -/
private theorem tendsto_legendrePolynomialP_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ => legendrePolynomialP n x) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_angularPolynomial_le
  let θ := Real.arccos x
  have hθ : θ ∈ Ioo (0 : ℝ) π := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have he := Real.cos_arccos hx.1.le hx.2.le
  let C := B / Real.sqrt (Real.sin θ)
  have hn := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv := (tendsto_inv_atTop_zero.comp hn).const_mul C
  simp only [mul_zero] at hinv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hinv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hp := angularPolynomial_norm_le hbound hθ n
  rw [show Real.cos θ = x from he] at hp
  change ‖legendrePolynomialP n x‖ ≤ C * (Real.sqrt (n : ℝ))⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hs, mul_comm]
  exact hp

/-! The Christoffel–Darboux kernel handles the locally vanishing remainder. The sign kernel,
which supplies the jump, has an exactly telescoping Legendre sum. -/

/-- Partial sum of the Legendre expansion. -/
private def partialSum (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, legendreCoeff f n * legendrePolynomialP n x

/-- Legendre projection kernel. -/
private def kernel (N : ℕ) (x t : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ((n : ℂ) + 1 / 2) * legendrePolynomialP n x * legendrePolynomialP n t

/-- Christoffel–Darboux identity after clearing the difference of arguments. -/
private theorem sub_mul_kernel (n : ℕ) (x t : ℂ) :
    (x - t) * kernel (n + 1) x t = ((n : ℂ) + 1) / 2 *
      (legendrePolynomialP (n + 1) x * legendrePolynomialP n t -
        legendrePolynomialP n x * legendrePolynomialP (n + 1) t) := by
  induction n with
  | zero =>
    simp [kernel, legendrePolynomialP_zero, legendrePolynomialP_one]
    ring
  | succ n ih =>
    rw [kernel, Finset.sum_range_succ, ← kernel, mul_add, ih]
    have hx := legendrePolynomialP_recurrence n x
    have ht := legendrePolynomialP_recurrence n t
    push_cast
    linear_combination -(legendrePolynomialP (n + 1) t / 2) * hx +
      (legendrePolynomialP (n + 1) x / 2) * ht

/-- Integrating against the projection kernel gives the partial sum. -/
private theorem partialSum_eq_integral_kernel {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) (N : ℕ) (x : ℝ) :
    partialSum f N x = ∫ t : ℝ in (-1)..1, f t * kernel N x t := by
  unfold partialSum
  calc
    _ = ∑ n ∈ Finset.range N, ∫ t : ℝ in (-1)..1,
        f t * (((n : ℂ) + 1 / 2) * legendrePolynomialP n x * legendrePolynomialP n t) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [legendreCoeff, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ => by ring
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [kernel, mul_sum]
      · intro n _
        exact hf.mul_continuousOn (((continuous_const.mul
          (continuous_legendrePolynomialP_ofReal n))).continuousOn)

/-- Legendre partial sums respect addition. -/
private theorem partialSum_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (N : ℕ) (x : ℝ) :
    partialSum (fun t => f t + g t) N x = partialSum f N x + partialSum g N x := by
  unfold partialSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [legendreCoeff, add_mul]
  rw [intervalIntegral.integral_add
    (hf.mul_continuousOn (continuous_legendrePolynomialP_ofReal n).continuousOn)
    (hg.mul_continuousOn (continuous_legendrePolynomialP_ofReal n).continuousOn)]
  ring

/-- Constant factors pass through partial summation. -/
private theorem partialSum_const_mul (f : ℝ → ℂ) (c : ℂ) (N : ℕ) (x : ℝ) :
    partialSum (fun t => c * f t) N x = c * partialSum f N x := by
  unfold partialSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [legendreCoeff, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Legendre partial sums reproduce constants. -/
private theorem partialSum_const (c : ℂ) (n : ℕ) (x : ℝ) :
    partialSum (fun _ => c) (n + 1) x = c := by
  have horth (k : ℕ) : ∫ t : ℝ in (-1)..1, legendrePolynomialP k t =
      if k = 0 then 2 else 0 := by
    have h := legendre_orthogonality 0 k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [legendrePolynomialP_zero, one_mul, ↓reduceIte, Nat.cast_zero, mul_zero,
        zero_add, div_one] using h
    · simpa only [legendrePolynomialP_zero, one_mul, ite_eq_right hk.ne, ite_eq_right hk.ne']
        using h
  calc
    partialSum (fun _ => c) (n + 1) x = c * partialSum (fun _ => 1) (n + 1) x := by
      simpa only [mul_one] using partialSum_const_mul (fun _ => 1) c (n + 1) x
    _ = _ := by
      have hsum : partialSum (fun _ => 1) (n + 1) x = 1 := by
        unfold partialSum
        simp only [legendreCoeff, one_mul, horth]
        rw [Finset.sum_eq_single 0]
        · norm_num [legendrePolynomialP_zero]
        · intro k _ hne
          simp [hne]
        · simp
      rw [hsum, mul_one]

/-- Partial sum of the sign function via the singular kernel. -/
private theorem partialSum_signKernel {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (n : ℕ) :
    partialSum (LegendreSingular.signKernel x) (n + 1) x =
      legendrePolynomialP (n + 1) x * legendrePolynomialP n x := by
  have hzero : legendreCoeff (LegendreSingular.signKernel x) 0 = x := by
    simp only [legendreCoeff, legendrePolynomialP_zero, Nat.cast_zero, zero_add, mul_one]
    rw [show (∫ t : ℝ in (-1)..1, LegendreSingular.signKernel x t) =
        ∫ t : ℝ in (-1)..1, LegendreSingular.signKernel x t * (fun _ : ℝ => (1 : ℂ)) t by simp,
      LegendreSingular.integral_signed continuous_const hx]
    simp only [intervalIntegral.integral_const, ofReal_sub, Complex.real_smul, mul_one]
    norm_num
    ring
  have hsucc (k : ℕ) : legendreCoeff (LegendreSingular.signKernel x) (k + 1) =
      legendrePolynomialP (k + 2) x - legendrePolynomialP k x := by
    rw [legendreCoeff, LegendreSingular.integral_signed_legendre k hx, ← mul_div_assoc, ← mul_assoc]
    have hk : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (show 2 * k + 3 ≠ 0 by omega)
    rw [show (((k + 1 : ℕ) : ℂ) + 1 / 2) * 2 = 2 * (k : ℂ) + 3 by push_cast; ring,
      mul_div_cancel_left₀ _ hk]
  induction n with
  | zero => simp [partialSum, hzero, legendrePolynomialP_one, legendrePolynomialP_zero]
  | succ n ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih, hsucc]
    ring

/-- Model jump with prescribed one-sided values. -/
private def jumpPart (x : ℝ) (fm fp : ℂ) (t : ℝ) : ℂ :=
  (fm + fp) / 2 + (fm - fp) / 2 * LegendreSingular.signKernel x t

/-- The sign kernel is interval integrable. -/
private theorem intervalIntegrable_signKernel {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (LegendreSingular.signKernel x) volume (-1) 1 := by
  obtain ⟨hl, hr⟩ := LegendreSingular.integrable_signed
    (f := fun _ => (1 : ℂ)) continuous_const hx
  simpa only [mul_one] using hl.trans hr

/-- The jump model is interval integrable. -/
private theorem intervalIntegrable_jumpPart {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (fm fp : ℂ) :
    IntervalIntegrable (jumpPart x fm fp) volume (-1) 1 :=
  (continuous_const.intervalIntegrable _ _).add ((intervalIntegrable_signKernel hx).const_mul _)

/-- Partial sums of the jump converge to the midpoint value. -/
private theorem tendsto_partialSum_jumpPart {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (fm fp : ℂ) :
    Tendsto (fun n : ℕ => partialSum (jumpPart x fm fp) (n + 1) x)
      atTop (𝓝 ((fm + fp) / 2)) := by
  have hp := tendsto_legendrePolynomialP_zero hx
  have hp' : Tendsto (fun n : ℕ => legendrePolynomialP (n + 1) x) atTop (𝓝 0) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun _ : ℕ => (fm + fp) / 2) atTop (𝓝 ((fm + fp) / 2)) :=
    tendsto_const_nhds
  have ht := hc.add ((hp'.mul hp).const_mul ((fm - fp) / 2))
  simp only [mul_zero, add_zero] at ht
  refine ht.congr fun n => ?_
  unfold jumpPart
  rw [partialSum_add (continuous_const.intervalIntegrable _ _)
    ((intervalIntegrable_signKernel hx).const_mul _), partialSum_const, partialSum_const_mul,
    partialSum_signKernel hx]

/-- Difference quotient after subtracting the jump model. -/
private def jumpRemainderQuotient (f : ℝ → ℂ) (x : ℝ) (fm fp : ℂ) (t : ℝ) : ℂ :=
  (f t - jumpPart x fm fp t) / ((x : ℂ) - t)

/-- The average and half-jump control the model norm. -/
private theorem norm_jumpPart_le (x : ℝ) (fm fp : ℂ) (t : ℝ) :
    ‖jumpPart x fm fp t‖ ≤ ‖(fm + fp) / 2‖ + ‖(fm - fp) / 2‖ := by
  have hs : ‖LegendreSingular.signKernel x t‖ ≤ 1 := by
    rcases lt_trichotomy t x with h | rfl | h
    · rw [LegendreSingular.signKernel_of_lt h, norm_one]
    · simp only [LegendreSingular.signKernel, sub_self, abs_zero, ofReal_zero, zero_div, norm_zero,
        zero_le_one]
    · rw [LegendreSingular.signKernel_of_gt h, norm_neg, norm_one]
  have hbound : ‖(fm - fp) / 2 * LegendreSingular.signKernel x t‖ ≤ ‖(fm - fp) / 2‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hs
  unfold jumpPart
  exact (norm_add_le _ _).trans (add_le_add (le_refl _) hbound)

/-- Pointwise estimate on the remainder quotient. -/
private theorem norm_jumpRemainderQuotient_le (f : ℝ → ℂ) (x : ℝ) (fm fp : ℂ) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C)
    (hloc : ∀ t ∈ Ioo (0 : ℝ) δ,
      ‖f (x - t) - fm‖ ≤ C * t ∧ ‖f (x + t) - fp‖ ≤ C * t) (t : ℝ) :
    ‖jumpRemainderQuotient f x fm fp t‖ ≤
      C + δ⁻¹ * (‖f t‖ + (‖(fm + fp) / 2‖ + ‖(fm - fp) / 2‖)) := by
  have hc : 0 ≤ δ⁻¹ * (‖f t‖ + (‖(fm + fp) / 2‖ + ‖(fm - fp) / 2‖)) := by positivity
  unfold jumpRemainderQuotient
  rw [norm_div, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  by_cases h : |x - t| < δ
  · have hnear : ‖f t - jumpPart x fm fp t‖ / |x - t| ≤ C := by
      rcases lt_trichotomy t x with htx | rfl | hxt
      · rw [abs_of_pos (sub_pos.mpr htx)] at h ⊢
        have hleft := (hloc (x - t) ⟨sub_pos.mpr htx, h⟩).1
        rw [show x - (x - t) = t by ring] at hleft
        rw [jumpPart, LegendreSingular.signKernel_of_lt htx,
          show (fm + fp) / 2 + (fm - fp) / 2 * 1 = fm by ring]
        exact (div_le_iff₀ (sub_pos.mpr htx)).mpr hleft
      · simp [hC.le]
      · rw [abs_of_neg (sub_neg.mpr hxt), neg_sub] at h ⊢
        have hright := (hloc (t - x) ⟨sub_pos.mpr hxt, h⟩).2
        rw [show x + (t - x) = t by ring] at hright
        rw [jumpPart, LegendreSingular.signKernel_of_gt hxt,
          show (fm + fp) / 2 + (fm - fp) / 2 * (-1) = fp by ring]
        exact (div_le_iff₀ (sub_pos.mpr hxt)).mpr hright
    exact hnear.trans (le_add_of_nonneg_right hc)
  have hfar : δ ≤ |x - t| := le_of_not_gt h
  have hnorm := (norm_sub_le (f t) (jumpPart x fm fp t)).trans
    (add_le_add (le_refl ‖f t‖) (norm_jumpPart_le x fm fp t))
  have hn := (div_le_div_of_nonneg_right hnorm (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) hδ hfar)
  exact hn.trans (by rw [div_eq_mul_inv, mul_comm]; exact le_add_of_nonneg_left hC.le)

/-- The jump-subtracted quotient is interval integrable. -/
private theorem intervalIntegrable_jumpRemainderQuotient {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hw : IntervalIntegrable (fun t => ‖f t‖ * endpointWeight t) volume (-1) 1)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (fm fp : ℂ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hloc : ∀ t ∈ Ioo (0 : ℝ) δ,
      ‖f (x - t) - fm‖ ≤ C * t ∧ ‖f (x + t) - fp‖ ≤ C * t) :
    IntervalIntegrable (jumpRemainderQuotient f x fm fp) volume (-1) 1 ∧
      IntervalIntegrable (fun t => ‖jumpRemainderQuotient f x fm fp t‖ * endpointWeight t)
        volume (-1) 1 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hj := intervalIntegrable_jumpPart hx fm fp
  have hfi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hf
  have hwi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hw
  have hji := (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hj
  let G := jumpRemainderQuotient f x fm fp
  let M := ‖(fm + fp) / 2‖ + ‖(fm - fp) / 2‖
  have hm : AEStronglyMeasurable G (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    unfold G jumpRemainderQuotient
    simp only [div_eq_mul_inv]
    have hd : Measurable (fun t : ℝ => ((x : ℂ) - t)⁻¹) := by fun_prop
    exact (hfi.aestronglyMeasurable.sub hji.aestronglyMeasurable).mul hd.aestronglyMeasurable
  have hW :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp intervalIntegrable_endpointWeight
  have hb : ∀ t, ‖G t‖ ≤ C + δ⁻¹ * (‖f t‖ + M) :=
    norm_jumpRemainderQuotient_le f x fm fp hδ hC hloc
  have hWpos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
    nlinarith [ht.1, ht.2]
  let B (t : ℝ) := C * endpointWeight t +
    δ⁻¹ * (‖f t‖ * endpointWeight t + M * endpointWeight t)
  have hB : IntegrableOn B (Ioo (-1 : ℝ) 1) :=
    (hW.const_mul C).add ((hwi.add (hW.const_mul M)).const_mul δ⁻¹)
  have hgw : IntegrableOn (fun t => ‖G t‖ * endpointWeight t) (Ioo (-1 : ℝ) 1) := by
    refine hB.mono' (hm.norm.mul hW.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))]
      with t ht
    have hpos : 0 ≤ endpointWeight t := Real.rpow_nonneg (hWpos t ht).le _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hpos)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb t) hpos
      _ = _ := by unfold B; ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (hgw.mono' hm ?_),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr hgw⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))]
    with t ht
  have h1 : 1 ≤ endpointWeight t := by
    unfold endpointWeight
    calc
      1 = (1 : ℝ) ^ (-(1 / 4 : ℝ)) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (hWpos t ht) (by nlinarith [sq_nonneg t]) (by norm_num)
  exact le_mul_of_one_le_right (norm_nonneg _) h1

/-- Christoffel–Darboux reduction of the remainder partial sum. -/
private theorem partialSum_remainder_eq {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (fm fp : ℂ) (n : ℕ) (hg : IntervalIntegrable (jumpRemainderQuotient f x fm fp) volume (-1) 1) :
    partialSum (fun t => f t - jumpPart x fm fp t) (n + 1) x = ((n : ℂ) + 1) / 2 *
      (legendrePolynomialP (n + 1) x * (∫ t : ℝ in (-1)..1,
          jumpRemainderQuotient f x fm fp t * legendrePolynomialP n t) -
        legendrePolynomialP n x * (∫ t : ℝ in (-1)..1,
          jumpRemainderQuotient f x fm fp t * legendrePolynomialP (n + 1) t)) := by
  let g := jumpRemainderQuotient f x fm fp
  rw [partialSum_eq_integral_kernel (hf.sub (intervalIntegrable_jumpPart hx fm fp))]
  have hi (k : ℕ) : IntervalIntegrable (fun t => g t * legendrePolynomialP k t) volume (-1) 1 :=
    hg.mul_continuousOn (continuous_legendrePolynomialP_ofReal k).continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hi n).const_mul _) ((hi (n + 1)).const_mul _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne x] with t ht _
  have hxz : (x : ℂ) - t ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne ht.symm)
  have he : f t - jumpPart x fm fp t = (x - (t : ℂ)) * g t := by
    unfold g jumpRemainderQuotient
    field_simp [hxz]
  calc
    _ = g t * ((x - (t : ℂ)) * kernel (n + 1) x t) := by rw [he]; ring
    _ = _ := by rw [sub_mul_kernel]; ring

/-- Comparison of square roots of consecutive positive indices. -/
private theorem sqrt_succ_le_sqrt_two_mul_sqrt {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n + 1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.sqrt_le_sqrt (by linarith)

/-- The shifted square-root normalization preserves coefficient decay. -/
private theorem tendsto_sqrt_succ_mul_integral_legendre {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume (-1) 1)
    (hw : IntervalIntegrable (fun t => ‖g t‖ * endpointWeight t) volume (-1) 1) :
    Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℝ) : ℂ) *
      ∫ t : ℝ in (-1)..1, g t * legendrePolynomialP n t) atTop (𝓝 0) := by
  let q (n : ℕ) : ℂ := (Real.sqrt (n + 1 : ℝ) : ℂ) / (Real.sqrt n : ℂ)
  have hq : IsBoundedUnder (· ≤ ·) atTop (norm ∘ q) := by
    apply isBoundedUnder_of_eventually_le (a := Real.sqrt 2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_def, q, norm_div, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))).mpr
      (sqrt_succ_le_sqrt_two_mul_sqrt hn)
  refine ((tendsto_sqrt_mul_integral_legendre hg hw).zero_mul_isBoundedUnder_le hq).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : (Real.sqrt n : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  unfold q
  field_simp [hs]

/-- The jump-subtracted partial sum tends to zero. -/
private theorem tendsto_partialSum_remainder {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (fm fp : ℂ)
    (hg : IntervalIntegrable (jumpRemainderQuotient f x fm fp) volume (-1) 1)
    (hw : IntervalIntegrable (fun t => ‖jumpRemainderQuotient f x fm fp t‖ * endpointWeight t)
      volume (-1) 1) :
    Tendsto (fun n : ℕ => partialSum (fun t => f t - jumpPart x fm fp t) (n + 1) x)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_angularPolynomial_le
  let θ := Real.arccos x
  have hθ : θ ∈ Ioo (0 : ℝ) π := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  let C := B / Real.sqrt (Real.sin θ)
  have hp (n : ℕ) : Real.sqrt (n : ℝ) * ‖legendrePolynomialP n x‖ ≤ C := by
    have hu := angularPolynomial_norm_le hbound hθ n
    rwa [show Real.cos θ = x from Real.cos_arccos hx.1.le hx.2.le] at hu
  let g := jumpRemainderQuotient f x fm fp
  let A (n : ℕ) : ℂ := ∫ t : ℝ in (-1)..1, g t * legendrePolynomialP n t
  let S (n : ℕ) : ℂ := (Real.sqrt (n + 1 : ℝ) : ℂ)
  have hpb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n : ℕ => S n * legendrePolynomialP n x) := by
    apply isBoundedUnder_of_eventually_le (a := Real.sqrt 2 * C)
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_def, S, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt 2 * Real.sqrt (n : ℝ)) * ‖legendrePolynomialP n x‖ :=
        mul_le_mul_of_nonneg_right (sqrt_succ_le_sqrt_two_mul_sqrt hn) (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hp n) (Real.sqrt_nonneg _)
  have hpb' : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n : ℕ => S n * legendrePolynomialP (n + 1) x) := by
    apply isBoundedUnder_of_eventually_le (a := C)
    exact Eventually.of_forall fun n => by
      simpa only [Function.comp_def, S, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.cast_add, Nat.cast_one] using hp (n + 1)
  have hA : Tendsto (fun n : ℕ => S n * A n) atTop (𝓝 0) :=
    tendsto_sqrt_succ_mul_integral_legendre hg hw
  have hA' : Tendsto (fun n : ℕ => S n * A (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, S, A] using
      (tendsto_sqrt_mul_integral_legendre hg hw).comp (tendsto_add_atTop_nat 1)
  have h₁ := isBoundedUnder_le_mul_tendsto_zero hpb' hA
  have h₂ := isBoundedUnder_le_mul_tendsto_zero hpb hA'
  have h := (h₁.sub h₂).const_mul (1 / 2 : ℂ)
  simp only [sub_zero, mul_zero] at h
  refine h.congr fun n => ?_
  rw [partialSum_remainder_eq hf hx fm fp n hg]
  have hS : S n * S n = (n : ℂ) + 1 := by
    unfold S
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_add, ofReal_natCast, ofReal_one]
  change (1 / 2 : ℂ) * (S n * legendrePolynomialP (n + 1) x * (S n * A n) -
    S n * legendrePolynomialP n x * (S n * A (n + 1))) = _
  have hfactor (a b : ℂ) : S n * a * (S n * b) = ((n : ℂ) + 1) * (a * b) := by
    calc
      _ = (S n * S n) * (a * b) := by ring
      _ = _ := by rw [hS]
  simp only [hfactor, A, g]
  ring

/-- The Legendre expansion converges to the average of the one-sided limits. -/
private theorem tendsto_partialSum {f : ℝ → ℂ} (hf : IntervalIntegrable f volume (-1) 1)
    (hw : IntervalIntegrable (fun t : ℝ => ‖f t‖ * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) volume (-1) 1)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (fm fp : ℂ)
    (hlocal : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ δ < min (x + 1) (1 - x) ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, ‖f (x - t) - fm‖ ≤ C * t ∧ ‖f (x + t) - fp‖ ≤ C * t) :
    Tendsto (fun n : ℕ => partialSum f n x) atTop (𝓝 ((fm + fp) / 2)) := by
  obtain ⟨δ, C, hδ, hC, _, hloc⟩ := hlocal
  obtain ⟨hg, hgw⟩ := intervalIntegrable_jumpRemainderQuotient hf hw hx fm fp hδ hC hloc
  have hr := tendsto_partialSum_remainder hf hx fm fp hg hgw
  have hj := tendsto_partialSum_jumpPart hx fm fp
  have h := hr.add hj
  rw [zero_add] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr fun n => ?_
  have hi := intervalIntegrable_jumpPart hx fm fp
  rw [← partialSum_add (hf.sub hi) hi]
  congr 1
  funext t
  exact sub_add_cancel _ _

end LegendreConvergence

/-- Dirichlet convergence of Fourier–Legendre sums: if `f` is integrable on `[-1, 1]`, the
weighted integral `∫_{-1}^1 |f(t)| (1 - t²)^{-1/4} dt` is finite, and near an interior point `x`
the function `f` satisfies one-sided linear bounds `|f(x ∓ t) - f_∓| ≤ C t`, then the partial
sums `∑_{n < N} a_n P_n(x)` of the Fourier–Legendre series tend to `(f_- + f_+) / 2`.
Temme, *Special Functions*, Theorem 6.6, p. 162, assumes `f` piecewise continuous with finite
one-sided derivatives, which implies both hypotheses. The weighted integrability is
Szegő's condition for equiconvergence with the Fourier cosine series; integrability alone does
not suffice (for `f(t) = (1 - t)^{-9/10}` the partial sums at `0` grow like `N^{3/10}`). -/
theorem tendsto_sum_legendreCoeff_of_one_sided_bound {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hw : IntervalIntegrable (fun t : ℝ => ‖f t‖ * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) volume (-1) 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (fm fp : ℂ) (hlocal : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ δ < min (x + 1) (1 - x) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) δ, ‖f (x - t) - fm‖ ≤ C * t ∧ ‖f (x + t) - fp‖ ≤ C * t) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, legendreCoeff f n * legendrePolynomialP n x)
      atTop (𝓝 ((fm + fp) / 2)) := by
  exact LegendreConvergence.tendsto_partialSum hf hw hx fm fp hlocal

/-- The coefficient formula from repeated integration by parts, with actual
one-sided endpoint derivatives, Temme §6.9.1. -/
theorem legendreCoeff_eq_integral_derivative (F : ℕ → ℝ → ℂ) (n : ℕ)
    (hcont : ∀ k ≤ n, ContinuousOn (F k) (Set.Icc (-1) 1))
    (hderiv : ∀ k < n, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (F k) (F (k + 1) x) (Set.Icc (-1) 1) x) :
    legendreCoeff (F 0) n = (2 * n + 1 : ℂ) / (2 ^ (n + 1) * n.factorial) *
      ∫ x : ℝ in (-1 : ℝ)..1, F n x * (1 - (x : ℂ) ^ 2) ^ n := by
  let R : ℝ[X] := (X ^ 2 - 1) ^ n
  let D (j : ℕ) (x : ℝ) : ℂ := ((derivative^[j] R).eval x : ℝ)
  have hD (j : ℕ) (x : ℝ) : HasDerivAt (D j) (D (j + 1) x) x := by
    simpa only [D, Function.iterate_succ_apply'] using
      ((derivative^[j] R).hasDerivAt x).ofReal_comp
  have hDc (j : ℕ) : Continuous (D j) :=
    continuous_ofReal.comp (derivative^[j] R).continuous
  have hzero (j : ℕ) (hj : j < n) (x : ℝ) (hx : x ^ 2 = 1) : D j x = 0 := by
    have hdvd : (X - C x) ^ n ∣ R := by
      apply pow_dvd_pow_of_dvd
      refine ⟨X + C x, ?_⟩
      rw [← C_1, ← hx, map_pow]
      ring
    have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd j hdvd
    have he : X - C x ∣ derivative^[j] R := (dvd_pow_self _ (by omega)).trans hd
    have hz : (derivative^[j] R).eval x = 0 := dvd_iff_isRoot.mp he
    simp only [D, hz, ofReal_zero]
  have hU : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hparts (j : ℕ) : ∀ k : ℕ, k + j ≤ n →
      (∫ x : ℝ in (-1 : ℝ)..1, F k x * D j x) =
        (-1 : ℂ) ^ j * ∫ x : ℝ in (-1 : ℝ)..1, F (k + j) x * D 0 x := by
    induction j with
    | zero => intro k hk; simp
    | succ j ih =>
      intro k hk
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivWithinAt (F k) (F (k + 1) x) (Set.uIcc (-1 : ℝ) 1) x := by
        simpa only [hU] using hderiv k (by omega)
      have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hd
        (fun x _ => (hD j x).hasDerivWithinAt)
        ((hU ▸ hcont (k + 1) (by omega)).intervalIntegrable)
        ((hDc (j + 1)).intervalIntegrable _ _)
      rw [hzero j (by omega) 1 (by norm_num), hzero j (by omega) (-1) (by norm_num)] at he
      simp only [mul_zero, sub_zero, zero_sub] at he
      rw [he, ih (k + 1) (by omega)]
      rw [show k + 1 + j = k + (j + 1) by omega, pow_succ]
      ring
  have hrod : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      legendrePolynomialP n x = (2 ^ n * n.factorial : ℂ)⁻¹ * D n x := by
    intro x hx
    have hf : (fun t : ℝ => (t ^ 2 - 1) ^ n) = fun t => R.eval t := by
      funext t
      simp only [R, eval_pow, eval_sub, eval_X, eval_one]
    have hd : deriv^[n] (fun t : ℝ => (t ^ 2 - 1) ^ n) x =
        (derivative^[n] R).eval x := by
      rw [← iteratedDeriv_eq_iterate, hf, Polynomial.iteratedDeriv]
    rw [legendre_rodrigues n hx, hd]
    simp only [ofReal_mul, ofReal_inv, ofReal_pow, ofReal_ofNat, ofReal_natCast, D]
  have hint : (∫ x : ℝ in (-1 : ℝ)..1, F 0 x * legendrePolynomialP n x) =
      (2 ^ n * n.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ n * ∫ x : ℝ in (-1 : ℝ)..1, F n x * D 0 x) := by
    have hp := hparts n 0 (by omega)
    simp only [zero_add] at hp
    rw [← hp]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [hrod x hx]
    ring
  have hfinal : (-1 : ℂ) ^ n * (∫ x : ℝ in (-1 : ℝ)..1, F n x * D 0 x) =
      ∫ x : ℝ in (-1 : ℝ)..1, F n x * (1 - (x : ℂ) ^ 2) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [D, Function.iterate_zero_apply, R]
    simp only [eval_pow, eval_sub, eval_X, eval_one, ofReal_pow, ofReal_sub, ofReal_one]
    rw [show (1 : ℂ) - (x : ℂ) ^ 2 = -1 * ((x : ℂ) ^ 2 - 1) by ring, mul_pow]
    ring
  rw [legendreCoeff, hint, hfinal, pow_succ]
  ring

/-- Every complex polynomial of natural degree at most `N` is a linear combination
of the first `N+1` Legendre polynomials, as a polynomial identity on `ℂ`. -/
theorem exists_eq_sum_legendrePolynomialP_of_natDegree_le
    (P : Polynomial ℂ) (N : ℕ) (hP : P.natDegree ≤ N) :
    ∃ a : ℕ → ℂ, ∀ z : ℂ, P.eval z =
      ∑ n ∈ Finset.range (N + 1), a n * legendrePolynomialP n z := by
  let S : Polynomial.Sequence ℂ :=
    { elems' := JacobiDiscriminant.jacobiPolynomial 0 0
      degree_eq' := fun n => by
        have hc := JacobiDiscriminant.jacobiCoefficient_diag_ne_zero (by norm_num : -1 < (0 : ℝ))
          (by norm_num : -1 < (0 : ℝ)) n
        have hd := JacobiDiscriminant.jacobiPolynomial_natDegree_lc 0 0 n hc
        have hl : (JacobiDiscriminant.jacobiPolynomial 0 0 n).leadingCoeff ≠ 0 := by
          rw [hd.2]
          exact mul_ne_zero hc (pow_ne_zero _ (by norm_num))
        rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hl), hd.1] }
  have hunit (n : ℕ) : IsUnit (S n).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero n))
  have hspan : P ∈ Submodule.span ℂ (S '' Set.Iic N) := by
    rw [S.span_degreeLE (fun n _ => hunit n), mem_degreeLE]
    exact degree_le_natDegree.trans (by exact_mod_cast hP)
  have hset : (↑(Finset.range (N + 1)) : Set ℕ) = Set.Iic N := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_range, Set.mem_Iic, Nat.lt_succ_iff]
  rw [← hset] at hspan
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hspan
  have hval (n : ℕ) (z : ℂ) : (S n).eval z = legendrePolynomialP n z := by
    exact JacobiDiscriminant.eval_jacobiPolynomial (by norm_num) 0 n z
  refine ⟨a, fun z => ?_⟩
  have he := congrArg (fun q : Polynomial ℂ => q.eval z) ha
  simpa only [eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C, hval] using he.symm

/-- An L² function on `[-1,1]` with every Legendre coefficient zero vanishes almost everywhere. -/
theorem ae_eq_zero_of_legendreCoeff_eq_zero {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hc : ∀ n : ℕ, legendreCoeff f n = 0) :
    f =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
  let μ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hp (n : ℕ) : MemLp (fun x : ℝ => legendrePolynomialP n x) 2 μ := by
    apply MemLp.of_bound (continuous_legendrePolynomialP_ofReal n).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact norm_legendrePolynomialP_le_one n (abs_le.mpr hx)
  have hi (n : ℕ) : Integrable (fun x : ℝ => f x * legendrePolynomialP n x) μ :=
    hf.integrable_mul (hp n)
  have hzero (n : ℕ) : (∫ x : ℝ, f x * legendrePolynomialP n x ∂μ) = 0 := by
    dsimp only [μ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_mul_legendrePolynomialP_eq, hc n, mul_zero]
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) μ := by
    refine ⟨1, one_pos, ?_⟩
    simpa only [one_mul, μ, IntegrableOn, Function.comp_def] using
      (Real.continuous_exp.comp continuous_abs).integrableOn_Icc (μ := volume)
  apply TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hf
  intro n
  obtain ⟨a, ha⟩ := exists_eq_sum_legendrePolynomialP_of_natDegree_le (X ^ n : ℂ[X]) n
    (by simp only [natDegree_X_pow, le_refl])
  simp only [eval_pow, eval_X] at ha
  have he (x : ℝ) : (algebraMap ℝ ℂ x) ^ n * f x =
      ∑ j ∈ Finset.range (n + 1), a j * (f x * legendrePolynomialP j x) := by
    rw [Complex.coe_algebraMap, ha (x : ℂ), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum (Finset.range (n + 1)) (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul, hzero, mul_zero, Finset.sum_const_zero]

/-- Absolute summability of the Legendre coefficient norms gives uniform convergence on `[-1,1]`
for a continuous datum. -/
theorem tendstoUniformlyOn_sum_legendreCoeff_of_summable_norm {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hc : Summable (fun n : ℕ => ‖legendreCoeff f n‖)) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => ∑ n ∈ Finset.range N,
        legendreCoeff f n * legendrePolynomialP n x)
      f Filter.atTop (Set.Icc (-1 : ℝ) 1) := by
  let c := legendreCoeff f
  let S := fun x : ℝ => ∑' n : ℕ, c n * legendrePolynomialP n x
  have hPn (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ‖legendrePolynomialP n x‖ ≤ 1 := norm_legendrePolynomialP_le_one n (abs_le.mpr hx)
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ‖c n * legendrePolynomialP n x‖ ≤ ‖c n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hPn n x hx)
  have hsum := tendstoUniformlyOn_tsum_nat hc hb
  have hS : ContinuousOn S (Set.Icc (-1 : ℝ) 1) :=
    hsum.continuousOn (Filter.Eventually.of_forall (fun N =>
      (continuous_finsetSum _ fun n _ =>
        (continuous_legendrePolynomialP_ofReal n).const_mul (c n)).continuousOn)).frequently
  have hI (m : ℕ) : (∫ x : ℝ in (-1 : ℝ)..1, S x * legendrePolynomialP m x) =
      (∫ x : ℝ in (-1 : ℝ)..1, f x * legendrePolynomialP m x) := by
    have hinterval (x : ℝ) (hx : x ∈ Set.uIoc (-1 : ℝ) 1) :
        x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact ⟨hx.1.le, hx.2⟩
    have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
        ‖c n * legendrePolynomialP n x * legendrePolynomialP m x‖ ≤ ‖c n‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hPn m x hx)).trans (hb n x hx)
    have hint : HasSum (fun n : ℕ => ∫ x : ℝ in (-1 : ℝ)..1,
        c n * legendrePolynomialP n x * legendrePolynomialP m x)
        (∫ x : ℝ in (-1 : ℝ)..1, S x * legendrePolynomialP m x) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun x => S x * legendrePolynomialP m x)
      (fun n _ => ‖c n‖)
      (fun n => (((continuous_legendrePolynomialP_ofReal n).const_mul (c n)).mul
        (continuous_legendrePolynomialP_ofReal m)).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun x hx => hbound n x (hinterval x hx))
      (Filter.Eventually.of_forall fun _ _ => hc) intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx =>
        (hc.of_norm_bounded (fun n => hb n x (hinterval x hx))).hasSum.mul_right
          (legendrePolynomialP m x))
    have hterm (n : ℕ) :
        (∫ x : ℝ in (-1 : ℝ)..1,
          c n * legendrePolynomialP n x * legendrePolynomialP m x) =
          if n = m then c m * (2 / (2 * m + 1)) else 0 := by
      rw [show (fun x : ℝ => c n * legendrePolynomialP n x * legendrePolynomialP m x) =
        fun x : ℝ => c n * (legendrePolynomialP n x * legendrePolynomialP m x) by
          funext x; ring,
        intervalIntegral.integral_const_mul, legendre_orthogonality]
      by_cases hnm : n = m
      · subst n
        simp only [ite_true]
      · simp only [ite_eq_right hnm, mul_zero]
    simp_rw [hterm] at hint
    rw [hint.unique (hasSum_ite_eq m (c m * (2 / (2 * m + 1)))),
      integral_mul_legendrePolynomialP_eq]
    ring
  have hg : MemLp (fun x : ℝ => S x - f x) 2
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hS.sub hf).aestronglyMeasurable measurableSet_Icc)).mpr
      (((hS.sub hf).norm.pow 2).integrableOn_Icc (μ := volume))
  have hz (m : ℕ) : legendreCoeff (fun x : ℝ => S x - f x) m = 0 := by
    rw [legendreCoeff]
    have hu : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub
      ((hu ▸ (hS.mul (continuous_legendrePolynomialP_ofReal m).continuousOn)).intervalIntegrable)
      ((hu ▸ (hf.mul (continuous_legendrePolynomialP_ofReal m).continuousOn)).intervalIntegrable),
      hI, sub_self, mul_zero]
  have he := MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1)
    (ae_eq_zero_of_legendreCoeff_eq_zero hg hz) (hS.sub hf) continuousOn_const
  apply hsum.congr_right
  intro x hx
  exact sub_eq_zero.mp (he hx)

/-- Legendre coefficients of a plane wave have factorial decay, including zero real frequency. -/
theorem norm_legendreCoeff_exp_le (a : ℝ) (n : ℕ) :
    ‖legendreCoeff (fun x : ℝ => exp (I * a * x)) n‖ ≤
      2 * (2 * (n : ℝ) + 1) * |a| ^ n / n.factorial := by
  let F (k : ℕ) (x : ℝ) := (I * a) ^ k * exp (I * a * x)
  have hc (k : ℕ) : Continuous (F k) := by dsimp only [F]; fun_prop
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (F k) (F (k + 1) x) x := by
    have he := (((hasDerivAt_id x).ofReal_comp.const_mul (I * a)).cexp).const_mul
      ((I * a) ^ k)
    have he' : HasDerivAt (F k)
        ((I * a) ^ k * (exp (I * a * x) * (I * a))) x := by
      simpa only [F, id_eq, ofReal_one, mul_one] using he
    apply he'.congr_deriv
    dsimp only [F]
    rw [pow_succ]
    ring
  have he := legendreCoeff_eq_integral_derivative F n (fun k _ => (hc k).continuousOn)
    (fun k _ x _ => (hd k x).hasDerivWithinAt)
  simp only [F, pow_zero, one_mul] at he
  have hnorm (x : ℝ) : ‖exp (I * a * x)‖ = 1 := by
    rw [norm_exp]
    have hr : (I * (a : ℂ) * x).re = 0 := by simp
    rw [hr, Real.exp_zero]
  have hi : ‖∫ x : ℝ in (-1 : ℝ)..1,
      ((I * a) ^ n * exp (I * a * x)) * (1 - (x : ℂ) ^ 2) ^ n‖ ≤ |a| ^ n * 2 := by
    have hb (x : ℝ) (hx : x ∈ Set.uIoc (-1 : ℝ) 1) :
        ‖((I * a) ^ n * exp (I * a * x)) * (1 - (x : ℂ) ^ 2) ^ n‖ ≤ |a| ^ n := by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hxs : x ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (by linarith [hx.1] : 0 ≤ x + 1) (by linarith [hx.2] : 0 ≤ 1 - x)]
      have hw : ‖(1 : ℂ) - (x : ℂ) ^ 2‖ ≤ 1 := by
        rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        nlinarith [sq_nonneg x]
      simp only [norm_mul, norm_pow, norm_I, one_mul, norm_real, Real.norm_eq_abs, hnorm,
        mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) hw)
    simpa only [sub_neg_eq_add, one_add_one_eq_two, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hpref : (2 * n + 1 : ℂ) / (2 ^ (n + 1) * n.factorial) =
      (((2 * (n : ℝ) + 1) / (2 ^ (n + 1) * n.factorial) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, norm_mul, hpref, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hden : (n.factorial : ℝ) ≤ 2 ^ (n + 1) * n.factorial :=
    le_mul_of_one_le_left (by positivity) hpow
  have hpre : (2 * (n : ℝ) + 1) / (2 ^ (n + 1) * n.factorial) ≤
      (2 * (n : ℝ) + 1) / n.factorial :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  calc
    _ ≤ ((2 * (n : ℝ) + 1) / n.factorial) * (|a| ^ n * 2) :=
      mul_le_mul hpre hi (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The norms of the Legendre coefficients of a plane wave form a summable sequence. -/
theorem summable_norm_legendreCoeff_exp (a : ℝ) :
    Summable (fun n : ℕ => ‖legendreCoeff (fun x : ℝ => exp (I * a * x)) n‖) := by
  have hs0 := Real.summable_pow_div_factorial |a|
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * |a| ^ n / n.factorial) := by
    simpa only [pow_one] using Real.summable_nat_pow_mul_pow_div_factorial 1 (abs_nonneg a)
  have hs : Summable (fun n : ℕ => 2 * (2 * (n : ℝ) + 1) * |a| ^ n / n.factorial) := by
    convert (hs1.mul_left 4).add (hs0.mul_left 2) using 1
    funext n
    ring
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_legendreCoeff_exp_le a)

/-- The Fourier–Legendre coefficient of a plane wave, in the entire spherical-Bessel
normalization. Positive, negative and zero real frequencies are all included. -/
theorem legendreCoeff_exp_eq_sphericalJ (a : ℝ) (n : ℕ) :
    legendreCoeff (fun x : ℝ => exp (I * a * x)) n =
      (2 * n + 1 : ℂ) * I ^ n * sphericalJ n a := by
  have hpositive (n : ℕ) {a : ℝ} (ha : 0 < a) :
      legendreCoeff (fun x : ℝ => exp (I * a * x)) n =
        (2 * n + 1 : ℂ) * I ^ n * sphericalJ n a := by
    have he := legendre_fourier_transform n ha
    have hint : (∫ x : ℝ in (-1 : ℝ)..1, exp (I * a * x) * legendrePolynomialP n x) =
        I ^ n * ((Real.sqrt (2 * Real.pi / a) : ℂ) * besselJ ((n : ℂ) + 1 / 2) a) := by
      rw [← mul_assoc, ← he]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show I * (a : ℂ) * x = I * x * a by ring]
      ring
    rw [legendreCoeff, hint, DLMF.Bessel.sqrt_mul_besselJ_nat_add_half n ha]
    ring
  have hparity (n : ℕ) (a : ℝ) :
      legendreCoeff (fun x : ℝ => exp (I * (-a) * x)) n =
        (-1 : ℂ) ^ n * legendreCoeff (fun x : ℝ => exp (I * a * x)) n := by
    have he := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun x : ℝ => exp (I * (-a) * x) * legendrePolynomialP n x)
    simp only [neg_neg] at he
    have hI : (∫ x : ℝ in (-1 : ℝ)..1, exp (I * (-a) * x) * legendrePolynomialP n x) =
        (-1 : ℂ) ^ n * ∫ x : ℝ in (-1 : ℝ)..1,
          exp (I * a * x) * legendrePolynomialP n x := by
      rw [← he, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      simp only [ofReal_neg]
      have hp : legendrePolynomialP n (-(x : ℂ)) =
          (-1 : ℂ) ^ n * legendrePolynomialP n x := by
        simpa only [legendrePolynomialP] using
          jacobi_reflection (by norm_num) (by norm_num) n (x : ℂ)
      rw [hp]
      have hexp : I * -(a : ℂ) * -(x : ℂ) = I * a * x := by ring
      rw [hexp]
      ring
    rw [legendreCoeff, legendreCoeff, hI]
    ring
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    calc
      (-1 : ℂ) ^ n * legendreCoeff (fun x : ℝ => exp (I * a * x)) n =
          legendreCoeff (fun x : ℝ => exp (I * (-a) * x)) n :=
        (hparity n a).symm
      _ = (2 * n + 1 : ℂ) * I ^ n * sphericalJ n (-a) :=
        by
          simpa only [ofReal_neg] using hpositive n (a := -a) (by linarith)
      _ = _ := by rw [sphericalJ_neg]; ring
  · cases n with
    | zero => norm_num [legendreCoeff, legendrePolynomialP_zero, sphericalJ_zero_zero]
    | succ n =>
      have hz := legendre_orthogonality 0 (n + 1)
      simp only [legendrePolynomialP_zero, one_mul,
        ite_eq_right (by omega : (0 : ℕ) ≠ n + 1)] at hz
      simp [legendreCoeff, hz, sphericalJ]
  · exact hpositive n hpos

/-- Uniform plane-wave expansion on the full orthogonality interval,
Temme (6.64); the spherical Bessel definition includes zero. -/
theorem tendstoUniformlyOn_legendre_plane_wave (a : ℝ) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => ∑ n ∈ range N,
        (2 * n + 1 : ℂ) * I ^ n * DLMF.Bessel.sphericalJ n a * legendrePolynomialP n x)
      (fun x : ℝ => exp (I * a * x)) atTop (Set.Icc (-1) 1) := by
  have h := tendstoUniformlyOn_sum_legendreCoeff_of_summable_norm
    (f := fun x : ℝ => exp (I * a * x)) (by fun_prop) (summable_norm_legendreCoeff_exp a)
  simpa only [legendreCoeff_exp_eq_sphericalJ] using h

/-- The Fourier–Legendre truncation is the unique least-squares polynomial of degree
at most `N`, with a full `L²` datum, Temme (6.58)–(6.62). -/
theorem legendre_partialSum_unique_leastSquares {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) (N : ℕ) :
    let S := fun x : ℝ => ∑ n ∈ range (N + 1), legendreCoeff f n * legendrePolynomialP n x
    ∀ P : Polynomial ℂ, P.natDegree ≤ N →
      (∫ x : ℝ in (-1 : ℝ)..1, ‖f x - S x‖ ^ 2) ≤
        (∫ x : ℝ in (-1 : ℝ)..1, ‖f x - P.eval (x : ℂ)‖ ^ 2) ∧
      ((∫ x : ℝ in (-1 : ℝ)..1, ‖f x - P.eval (x : ℂ)‖ ^ 2) =
        (∫ x : ℝ in (-1 : ℝ)..1, ‖f x - S x‖ ^ 2) ↔ ∀ x : ℝ, P.eval (x : ℂ) = S x) := by
  dsimp only
  let S := fun x : ℝ => ∑ n ∈ Finset.range (N + 1),
    legendreCoeff f n * legendrePolynomialP n x
  intro P hP
  obtain ⟨a, ha⟩ := exists_eq_sum_legendrePolynomialP_of_natDegree_le P N hP
  have hE := integral_norm_sub_sum_legendrePolynomialP_sq_of_memLp hf a (N + 1)
  have hS := integral_norm_sub_sum_legendrePolynomialP_sq_of_memLp hf
    (legendreCoeff f) (N + 1)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, add_zero] at hS
  have hnonneg (j : ℕ) : 0 ≤ 2 / (2 * (j : ℝ) + 1) * ‖a j - legendreCoeff f j‖ ^ 2 :=
    by positivity
  have hsum : 0 ≤ ∑ j ∈ Finset.range (N + 1),
      2 / (2 * (j : ℝ) + 1) * ‖a j - legendreCoeff f j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => hnonneg j
  have hPE : (∫ x : ℝ in (-1 : ℝ)..1, ‖f x - P.eval (x : ℂ)‖ ^ 2) =
      (∫ x : ℝ in (-1 : ℝ)..1, ‖f x - S x‖ ^ 2) +
        ∑ j ∈ Finset.range (N + 1),
          2 / (2 * (j : ℝ) + 1) * ‖a j - legendreCoeff f j‖ ^ 2 := by
    simp_rw [ha]
    rw [hE]
    dsimp only [S]
    rw [hS]
  refine ⟨by linarith [hPE], ?_⟩
  constructor
  · intro he
    have hz : (∑ j ∈ Finset.range (N + 1),
        2 / (2 * (j : ℝ) + 1) * ‖a j - legendreCoeff f j‖ ^ 2) = 0 := by linarith
    have hcoeff (j : ℕ) (hj : j ∈ Finset.range (N + 1)) : a j = legendreCoeff f j := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hz j hj
      have hw : (2 / (2 * (j : ℝ) + 1)) ≠ 0 := by positivity
      have hsquare : ‖a j - legendreCoeff f j‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left hw
      have hnorm : ‖a j - legendreCoeff f j‖ = 0 := by
        nlinarith [norm_nonneg (a j - legendreCoeff f j)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    intro x
    rw [ha]
    exact Finset.sum_congr rfl fun j hj => by rw [hcoeff j hj]
  · intro he
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [he x]

end DLMF.OrthogonalPolynomials
