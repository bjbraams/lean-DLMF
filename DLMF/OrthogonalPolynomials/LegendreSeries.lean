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
Summable coefficient norms then give uniform convergence for continuous data. Factorial
coefficient bounds and the spherical-Bessel Fourier bridge yield the uniform plane-wave
expansion, including zero frequency.
-/

public noncomputable section
open Complex MeasureTheory Filter Finset Polynomial Set DLMF.Hypergeometric
open DLMF.Bessel DLMF.Bessel.SphericalSeries
open scoped Topology Real Nat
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
  sorry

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
