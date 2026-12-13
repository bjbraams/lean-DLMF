/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.Legendre.Basic.Functions
public import DLMF.Legendre.Basic.Harmonics
import DLMF.Legendre.SeriesTools
import DLMF.Spheroidal.Equation
import DLMF.Spheroidal.Existence
import all DLMF.Spheroidal.Spectrum.GreenDerivative
import all DLMF.Spheroidal.Angular.ExpansionSupport
import all DLMF.Spheroidal.Angular.ProjectionBounds
import DLMF.Legendre.HarmonicsRodrigues
import DLMF.Legendre.Integer
import Mathlib.Analysis.PSeries
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.Spheroidal.FerrersProperties
import DLMFMathlib.Analysis.Calculus.IteratedDeriv.IdMul
import DLMF.Legendre.Integrals.FerrersGreen
import DLMF.Legendre.SpecialValues.IntegerDegrees
import DLMF.Legendre.Ferrers
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Hypergeometric.Continuation
import DLMF.Spheroidal.Basic.Equation
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Star
import DLMFMathlib.Analysis.Complex.EntireVanishingOnInterval

/-!
# First-kind angular spheroidal functions

The real functions `Ps` on `(-1, 1)` satisfy the normalization, power series,
zero count, orthogonality and expansion results of DLMF §30.4.

## Main results

* `integral_spheroidalPs_sq`.
* `ncard_zeros_spheroidalPs`.
* `hasSum_spheroidalPs`.
* `tendsto_spheroidalExpansion_L2`.
-/

public noncomputable section

open Complex Set Filter MeasureTheory DLMF.Legendre
open scoped Topology Real Nat InnerProductSpace

namespace DLMF.Spheroidal

open DLMF.OrthogonalPolynomials

/-! ### Helpers: reflection and Taylor coefficients -/

/-- `iteratedDeriv k (z f) 0 = k f^{(k-1)}(0)`. -/
private lemma iteratedDeriv_id_mul_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun z => z * f z) 0 = k * iteratedDeriv (k - 1) f 0 := by
  simp [iteratedDeriv_id_mul (hf.contDiff (n := k)).contDiffAt]

/-- `iteratedDeriv k (z² f) 0 = k (k-1) f^{(k-2)}(0)`. -/
private lemma iteratedDeriv_id_mul_id_mul_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun z => z * (z * f z)) 0 =
      k * (k - 1 : ℕ) * iteratedDeriv (k - 2) f 0 := by
  have h1 := iteratedDeriv_id_mul_zero (f := fun z => z * f z) (by fun_prop) k
  rw [h1, iteratedDeriv_id_mul_zero hf]
  rw [show k - 1 - 1 = k - 2 by omega]; ring

/-- Taylor recurrence of a solution of the factor equation:
`a_{k+2} - (k(k-1) + 2(m+1)k - c) a_k - γ² k(k-1) a_{k-2} = 0` with
`c = λ - m(m+1) + γ²`, `a_k = g^{(k)}(0)`. -/
private lemma isSpheroidalFactor_iteratedDeriv_recurrence {m : ℕ} {γ2 lam : ℝ} {g : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 lam g)
    (k : ℕ) :
    iteratedDeriv (k + 2) g 0 - ((k : ℂ) * (k - 1 : ℕ) + 2 * ((m : ℂ) + 1) * k -
        ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2)) * iteratedDeriv k g 0 -
      γ2 * ((k : ℂ) * (k - 1 : ℕ) * iteratedDeriv (k - 2) g 0) = 0 := by
  have hd := hg.differentiable
  have hd1 : Differentiable ℂ (deriv g) := fun z => ((hd.analyticAt z).deriv).differentiableAt
  have hd2 : Differentiable ℂ (deriv (deriv g)) :=
    fun z => ((hd1.analyticAt z).deriv).differentiableAt
  have hΦ : (fun z => deriv (deriv g) z - z * (z * deriv (deriv g) z) -
      2 * ((m : ℂ) + 1) * (z * deriv g z) +
      ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2) * g z - γ2 * (z * (z * g z))) = fun _ => 0 := by
    funext z; rw [← hg.ode z]; ring
  have h0 := congrArg (fun F => iteratedDeriv k F 0) hΦ
  simp only [iteratedDeriv_const, ite_self] at h0
  rw [show (fun z => deriv (deriv g) z - z * (z * deriv (deriv g) z) -
      2 * ((m : ℂ) + 1) * (z * deriv g z) +
      ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2) * g z - γ2 * (z * (z * g z))) =
      (deriv (deriv g) - (fun z => z * (z * deriv (deriv g) z)) -
        (fun z => (2 * ((m : ℂ) + 1)) * (z * deriv g z)) +
        (fun z => ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2) * g z) -
        (fun z => (γ2 : ℂ) * (z * (z * g z)))) from rfl] at h0
  rw [iteratedDeriv_sub, iteratedDeriv_add, iteratedDeriv_sub, iteratedDeriv_sub,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_id_mul_id_mul_zero hd2, iteratedDeriv_id_mul_zero hd1,
    iteratedDeriv_id_mul_id_mul_zero hd] at h0
  · rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ← iteratedDeriv_succ'] at h0
    have e1 : (k : ℂ) * iteratedDeriv (k - 1) (deriv g) 0 = k * iteratedDeriv k g 0 := by
      rcases k with _ | k
      · simp
      · simp [← iteratedDeriv_succ']
    have e2 : (k : ℂ) * ((k - 1 : ℕ) : ℂ) * iteratedDeriv (k - 2 + 1) (deriv g) 0 =
        (k : ℂ) * ((k - 1 : ℕ) : ℂ) * iteratedDeriv k g 0 := by
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 2 + 1 = k + 1 by omega, ← iteratedDeriv_succ']
    linear_combination h0 + 2 * ((m : ℂ) + 1) * e1 + e2
  all_goals
    have hc0 : ContDiff ℂ k g := hd.contDiff
    have hc1 : ContDiff ℂ k (deriv g) := hd1.contDiff
    have hc2 : ContDiff ℂ k (deriv (deriv g)) := hd2.contDiff
    apply ContDiff.contDiffAt
    try simp only [Pi.sub_def, Pi.add_def]
    fun_prop

/-- Iterated derivatives of an entire function real on `ℝ` are real on `ℝ`. -/
private lemma im_iteratedDeriv_ofReal_eq_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ x : ℝ, (g x).im = 0) (j : ℕ) :
    Differentiable ℂ (iteratedDeriv j g) ∧ ∀ x : ℝ, (iteratedDeriv j g x).im = 0 := by
  induction j with
  | zero => simpa using ⟨hg, hreal⟩
  | succ j ih =>
    rw [iteratedDeriv_succ]
    refine ⟨fun z => ((ih.1.analyticAt z).deriv).differentiableAt, fun x => ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => (iteratedDeriv j g t).im)
        (deriv (iteratedDeriv j g) x).im x := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ih.1 x).hasDerivAt.comp_ofReal)
      simpa only [Function.comp_def, Complex.imCLM_apply] using h
    have h0 : HasDerivAt (fun t : ℝ => (iteratedDeriv j g t).im) 0 x := by
      simp only [ih.2]; exact hasDerivAt_const x 0
    exact h1.unique h0

/-! ### Elementary properties of `𝖯s` (§30.4(i), (ii)) -/

/-- **Normalization** (DLMF 30.4.1): `∫_{-1}^1 (𝖯s^m_n(x, γ²))² dx = 2(n+m)!/((2n+1)(n-m)!)`.
Proved from `existsUnique_isSpheroidalPsFactor`. -/
@[dlmf 30.4.E1]
theorem integral_spheroidalPs_sq {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∫ x in (-1 : ℝ)..1, spheroidalPs n m x γ2 ^ 2 =
      2 / (2 * n + 1) * (((n + m).factorial : ℝ) / (n - m).factorial) := by
  rw [← (spheroidalPsFactor_spec hmn γ2).normalized]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [spheroidalPs, mul_pow]
  congr 1
  rw [← Real.rpow_mul_natCast h0, ← Real.rpow_natCast (1 - x ^ 2) m]
  congr 1
  push_cast; ring

/-! ### The Legendre case `γ = 0` -/

/-- At `γ = 0` the Gegenbauer polynomial `C_j^{(m+1/2)}` is a nonzero entire factor with
`λ = (m+j)(m+j+1)`. -/
private lemma mem_spheroidalSpectrum_zero (m j : ℕ) :
    ((m : ℝ) + j) * ((m : ℝ) + j + 1) ∈ spheroidalSpectrum m 0 := by
  set lamC : ℂ := (m : ℂ) + 1 / 2
  have hl : -1 / 2 < lamC.re := by
    simp [lamC]; linarith [(by positivity : (0 : ℝ) ≤ m)]
  refine ⟨fun z => DLMF.OrthogonalPolynomials.ultrasphericalPolynomial lamC j z,
      ⟨?_, fun z => ?_⟩, ?_⟩
  · intro z
    exact (DLMF.OrthogonalPolynomials.analyticOnNhd_ultrasphericalPolynomial lamC j z
      (mem_univ _)).differentiableAt
  · have h := DLMF.OrthogonalPolynomials.ultrasphericalPolynomial_differential_equation hl j z
    simp only [lamC] at h
    push_cast
    linear_combination h
  · intro h0
    have h1 := congrFun h0 1
    simp only [Pi.zero_apply] at h1
    rw [DLMF.OrthogonalPolynomials.ultrasphericalPolynomial_at_one] at h1
    have hp : DLMF.Hypergeometric.pochhammer (2 * lamC) j ≠ 0 := by
      apply DLMF.Hypergeometric.pochhammer_ne_zero_of_lt
      intro i _ h
      have := congrArg Complex.re h
      simp [lamC] at this
      linarith [(by positivity : (0 : ℝ) ≤ m), (by positivity : (0 : ℝ) ≤ i)]
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    exact hp (by simpa [hf] using h1)

/-- At `γ = 0` every element of the spectrum is `(m+j)(m+j+1)`: otherwise the Taylor
coefficients of a nonzero entire factor would grow like those of `(1-z²)^{-1}`. -/
private lemma exists_eq_of_mem_spheroidalSpectrum_zero {m : ℕ} {lam : ℝ}
    (h : lam ∈ spheroidalSpectrum m 0) : ∃ j : ℕ, lam = ((m : ℝ) + j) * ((m : ℝ) + j + 1) := by
  obtain ⟨g, hg, hne⟩ := h
  by_contra hcon
  push Not at hcon
  set a : ℕ → ℂ := fun k => iteratedDeriv k g 0
  set c : ℕ → ℝ := fun k => ((m : ℝ) + k) * ((m : ℝ) + k + 1) - lam
  have hc : ∀ k, c k ≠ 0 := fun k h => hcon k (by simp only [c] at h; linarith)
  have hrec : ∀ k, a (k + 2) = (c k : ℂ) * a k := by
    intro k
    have h := isSpheroidalFactor_iteratedDeriv_recurrence hg k
    have hk : (k : ℂ) * ((k - 1 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) := by
      rcases k with _ | k <;> simp
    simp only [c, a]
    push_cast
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero] at h
    linear_combination h + iteratedDeriv k g 0 * hk
  -- some coefficient is nonzero
  obtain ⟨k0, hk0⟩ : ∃ k0, a k0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext z
    have := Complex.hasSum_taylorSeries_of_entire hg.differentiable 0 z
    simp only [a] at hall
    simp only [hall, smul_zero] at this
    exact this.unique hasSum_zero
  have hnz : ∀ i, a (k0 + 2 * i) ≠ 0 := by
    intro i
    induction i with
    | zero => simpa using hk0
    | succ i ih =>
      rw [show k0 + 2 * (i + 1) = k0 + 2 * i + 2 by ring, hrec]
      exact mul_ne_zero (by exact_mod_cast hc _) ih
  -- the Taylor series converges at `z = 2`
  have hs := (Complex.hasSum_taylorSeries_of_entire hg.differentiable 0 2).summable
  have ht := hs.norm.tendsto_atTop_zero
  set b : ℕ → ℝ := fun i => ‖((k0 + 2 * i).factorial : ℂ)⁻¹ • ((2 : ℂ) - 0) ^ (k0 + 2 * i) •
    iteratedDeriv (k0 + 2 * i) g 0‖
  have hb : Tendsto b atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun i => by simp only [id]; omega) tendsto_id)
  have hbpos : ∀ i, 0 < b i := by
    intro i
    have := hnz i
    simp only [a] at this
    refine norm_pos_iff.mpr (smul_ne_zero ?_ (smul_ne_zero ?_ this))
    · exact inv_ne_zero (by exact_mod_cast (k0 + 2 * i).factorial_ne_zero)
    · norm_num
  -- eventually the sequence does not decrease
  obtain ⟨I, hI⟩ : ∃ I : ℕ, ∀ i ≥ I, b i ≤ b (i + 1) := by
    refine ⟨Nat.ceil (4 * |lam| + 1), fun i hi => ?_⟩
    set k := k0 + 2 * i
    have hk : 4 * |lam| + 1 ≤ k := by
      have := Nat.le_ceil (4 * |lam| + 1)
      have : (Nat.ceil (4 * |lam| + 1) : ℝ) ≤ i := by exact_mod_cast hi
      simp only [k]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ k0)]
    have hk1 : (1 : ℝ) ≤ k := by linarith [abs_nonneg lam]
    have hratio : ((k : ℝ) + 1) * (k + 2) ≤ 4 * |c k| := by
      have : c k ≥ (k : ℝ) * (k + 1) - |lam| := by
        simp only [c]
        nlinarith [le_abs_self lam, (by positivity : (0 : ℝ) ≤ m)]
      nlinarith [le_abs_self (c k)]
    have e : b (i + 1) = b i * (4 * |c k| / (((k : ℝ) + 1) * (k + 2))) := by
      simp only [b]
      rw [show k0 + 2 * (i + 1) = k + 2 by ring]
      have h2 := hrec k
      simp only [a] at h2
      rw [h2]
      simp only [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, sub_zero, Nat.factorial_succ, Nat.cast_mul]
      norm_num
      have hf : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
      ring
    rw [e]
    have : 1 ≤ 4 * |c k| / (((k : ℝ) + 1) * (k + 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [hbpos i]
  have hmono : ∀ i, b I ≤ b (I + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact ih.trans (hI _ (by omega))
  have hlim : Tendsto (fun i => b (I + i)) atTop (𝓝 0) :=
    hb.comp (tendsto_atTop_mono (fun i => by simp only [id]; omega) tendsto_id)
  have := ge_of_tendsto hlim (Filter.Eventually.of_forall hmono)
  linarith [hbpos I]

/-- `λ^m_n(0) = n(n+1)` (DLMF 30.3.3); the proof of `spheroidalEigenvalue_zero`. -/
theorem spheroidalEigenvalue_gamma_zero {n m : ℕ} (hmn : m ≤ n) :
    spheroidalEigenvalue n m 0 = (n : ℝ) * (n + 1) := by
  set f : ℕ → ℝ := fun j => ((m : ℝ) + j) * ((m : ℝ) + j + 1)
  have hf : StrictMono f := by
    intro i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    simp only [f]
    nlinarith [(by positivity : (0 : ℝ) ≤ m), (by positivity : (0 : ℝ) ≤ i)]
  obtain ⟨hmem, hcard⟩ := spheroidalEigenvalue_spec hmn 0
  obtain ⟨j, hj⟩ := exists_eq_of_mem_spheroidalSpectrum_zero hmem
  have hset : spheroidalSpectrum m 0 ∩ Iio (spheroidalEigenvalue n m 0) = f '' Iio j := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_image]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨i, rfl⟩ := exists_eq_of_mem_spheroidalSpectrum_zero hx
      exact ⟨i, hf.lt_iff_lt.mp (by rw [hj] at hlt; exact hlt), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mem_spheroidalSpectrum_zero m i, by rw [hj]; exact hf hi⟩
  rw [hset, hf.injective.encard_image, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_range] at hcard
  have hjn : j = n - m := by exact_mod_cast hcard
  rw [hj, hjn, Nat.cast_sub hmn]
  ring

/-- The sign of `Γ(1/2 - s)`: `(-1)^s Γ(1/2 - s) > 0`. -/
private lemma neg_one_pow_mul_Gamma_half_sub_pos (s : ℕ) :
    0 < (-1 : ℝ) ^ s * Real.Gamma (1 / 2 - s) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 + s)
  rw [show (1 : ℝ) - (1 / 2 + s) = 1 / 2 - s by ring,
    show π * (1 / 2 + (s : ℝ)) = s * π + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_nat_mul_pi] at h
  have hp : 0 < Real.Gamma (1 / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
  have hs : ((-1 : ℝ) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have : (-1 : ℝ) ^ s * Real.Gamma (1 / 2 - s) = π / Real.Gamma (1 / 2 + s) := by
    rw [eq_div_iff hp.ne']
    have h2 : Real.Gamma (1 / 2 + s) * Real.Gamma (1 / 2 - s) * (-1) ^ s = π := by
      rw [h]; field_simp [show ((-1 : ℝ) ^ s) ≠ 0 by positivity]
    linear_combination h2
  rw [this]; positivity

/-- `dᵐP_n/dzᵐ` is entire. -/
private lemma differentiable_iteratedDeriv_legendrePolynomialP (n m : ℕ) :
    Differentiable ℂ (iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n)) :=
  ((DLMF.Legendre.differentiable_legendrePolynomialP n).contDiff
    (n := ((m + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv' m

/-- `𝖯^m_n(x) = (1-x²)^{m/2} (-1)^m dᵐP_n(x)/dxᵐ` on `(-1, 1)` (DLMF 14.6.1). -/
private lemma ferrersP_eq_rpow_mul_iteratedDeriv_legendrePolynomialP (n m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ferrersP n m x = (((1 - x ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
      ((-1) ^ m * iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) x) := by
  rw [ferrersP_nat (n : ℂ) m hx]
  have : DLMF.Legendre.legendreP (n : ℂ) = DLMF.OrthogonalPolynomials.legendrePolynomialP n :=
    funext fun z => DLMF.Legendre.GeneratingSeries.legendreP_nat_eq_legendrePolynomialP n z
  rw [this]
  ring

/-- The factor `(-1)^m dᵐP_n/dzᵐ` is real on `ℝ`. -/
private lemma im_neg_one_pow_mul_iteratedDeriv_legendrePolynomialP (n m : ℕ) (x : ℝ) :
    ((-1) ^ m * iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) x).im = 0 := by
  have hG : Differentiable ℂ
      (fun z => (-1) ^ m * iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) z) :=
    (differentiable_const _).mul (differentiable_iteratedDeriv_legendrePolynomialP n m)
  set G := fun z => (-1) ^ m * iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) z
    with hGdef
  have hIoo : ∀ x ∈ Ioo (-1 : ℝ) 1, (G x).im = 0 := by
    intro x hx
    have h1 := ferrersP_real (n : ℝ) (m : ℝ) hx
    simp only [Complex.ofReal_natCast] at h1
    rw [ferrersP_eq_rpow_mul_iteratedDeriv_legendrePolynomialP n m hx, Complex.im_ofReal_mul] at h1
    have hpos : 0 < (1 - x ^ 2) ^ ((m : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hpos.ne'
    · exact h
  have hH : Differentiable ℂ (fun z => G z - (starRingEnd ℂ) (G ((starRingEnd ℂ) z))) := by
    intro z
    refine (hG z).sub ?_
    have := (differentiableAt_conj_conj_iff (f := G) (x := z)).mpr (hG _)
    exact this
  have h0 := hH.eq_zero_of_forall_mem_Ioo_ofReal_eq_zero (by norm_num : (-1 : ℝ) < 1)
    (fun y hy => by
      simp only [Complex.conj_ofReal]
      rw [sub_eq_zero, eq_comm, Complex.conj_eq_iff_im]
      exact hIoo y hy) x
  simp only [Complex.conj_ofReal, sub_eq_zero] at h0
  exact Complex.conj_eq_iff_im.mp h0.symm

/-- At `γ = 0`, `(-1)^m dᵐP_n/dzᵐ` is the normalized factor of `𝖯s^m_n`, given
`λ^m_n(0) = n(n+1)`. -/
private lemma isSpheroidalPsFactor_zero {n m : ℕ} (hmn : m ≤ n)
    (hev : spheroidalEigenvalue n m 0 = (n : ℝ) * (n + 1)) :
    IsSpheroidalPsFactor n m 0
      (fun z => (-1) ^ m *
          iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) z) := by
  set G := fun z => (-1) ^ m * iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n) z
    with hGdef
  have hG : Differentiable ℂ G :=
    (differentiable_const _).mul (differentiable_iteratedDeriv_legendrePolynomialP n m)
  have hreal : ∀ x : ℝ, (G x).im = 0 := im_neg_one_pow_mul_iteratedDeriv_legendrePolynomialP n m
  have hGre : ∀ x : ℝ, G x = ((G x).re : ℂ) := fun x => Complex.ext (by simp) (by simp [hreal])
  have hFG : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ferrersP n m x = (((1 - x ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * G x :=
    fun x hx => ferrersP_eq_rpow_mul_iteratedDeriv_legendrePolynomialP n m hx
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hG0 : G 0 = ferrersP n m 0 := by
    have := hFG 0 h0; simp at this; simpa using this.symm
  refine ⟨?_, hreal, ?_, fun he => ?_, fun ho => ?_⟩
  · -- the factor equation
    rw [hev]
    refine (DLMF.Spheroidal.Real.isSpheroidalSolution_iff_isSpheroidalFactor hG hreal).mp ?_
    refine DLMF.Spheroidal.Real.IsSpheroidalSolution.congr
        (DLMF.Spheroidal.Real.isSpheroidalSolution_ferrersP n m) ?_
    intro x hx
    rw [hFG x hx, Complex.re_ofReal_mul]
  · -- the normalization
    have ho := ferrers_orthogonality_degree n m n hmn
    simp only [↓reduceIte] at ho
    have hcongr : (∫ x : ℝ in (-1)..1, 1 * ferrersP n m x * ferrersP n m x) =
        ∫ x : ℝ in (-1)..1, (((1 - x ^ 2) ^ m * (G x).re ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
      filter_upwards [this] with t ht htm
      rw [uIoc_of_le (by norm_num)] at htm
      have htI : t ∈ Ioo (-1 : ℝ) 1 := ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩
      have hw : 0 ≤ 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
      have : ((1 - t ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = (1 - t ^ 2) ^ m := by
        rw [← Real.rpow_mul_natCast hw, ← Real.rpow_natCast (1 - t ^ 2) m]; congr 1; push_cast; ring
      rw [hFG t htI, ← this]
      conv_lhs => rw [hGre t]
      push_cast; ring
    rw [hcongr, intervalIntegral.integral_ofReal] at ho
    have ho' : ((∫ x : ℝ in (-1)..1, (1 - x ^ 2) ^ m * (G x).re ^ 2 : ℝ) : ℂ) =
        (((n + m).factorial : ℝ) / ((n - m).factorial * (n + 1 / 2)) : ℝ) := by
      rw [ho]; push_cast; ring
    rw [Complex.ofReal_inj] at ho'
    rw [ho']
    have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · -- the sign for `n - m` even
    obtain ⟨r, hr⟩ := he
    have hs : n + m = 2 * ((n + m) / 2) := by omega
    set s := (n + m) / 2
    have hz := ferrersP_apply_zero (n : ℂ) (m : ℂ)
    have e1 : ((n : ℂ) - m) / 2 + 1 = (r : ℂ) + 1 := by
      have : (n : ℂ) - m = ((n - m : ℕ) : ℂ) := by push_cast [Nat.cast_sub hmn]; ring
      rw [this, hr]; push_cast; ring
    have e2 : (1 - (n : ℂ) - m) / 2 = ((1 / 2 - s : ℝ) : ℂ) := by
      have : (n : ℂ) + m = ((n + m : ℕ) : ℂ) := by push_cast; ring
      rw [show (1 - (n : ℂ) - m) = 1 - ((n : ℂ) + m) by ring, this, hs]; push_cast; ring
    rw [e1, e2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_ofReal,
      show ((2 : ℂ) ^ (m : ℂ)) = ((2 ^ m : ℝ) : ℂ) by norm_cast] at hz
    rw [hG0, hz]
    have key := neg_one_pow_mul_Gamma_half_sub_pos s
    rw [show ((2 ^ m : ℝ) : ℂ) * (Real.sqrt π : ℂ) / ((r ! : ℂ) * (Real.Gamma (1 / 2 - s) : ℂ)) =
      ((2 ^ m * Real.sqrt π / (r ! * Real.Gamma (1 / 2 - s)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    have hf : (0 : ℝ) < r ! := by exact_mod_cast r.factorial_pos
    set C := Real.Gamma (1 / 2 - (s : ℝ))
    have hg : C ≠ 0 := by
      intro h; rw [h, mul_zero] at key; exact lt_irrefl _ key
    have : (-1 : ℝ) ^ s * (2 ^ m * Real.sqrt π / (r ! * C)) =
        2 ^ m * Real.sqrt π * ((-1) ^ s * C) / (r ! * C ^ 2) := by
      field_simp
    rw [this]
    have : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have : 0 < C ^ 2 := by positivity
    positivity
  · -- the sign for `n - m` odd
    obtain ⟨r, hr⟩ := ho
    have hs : n + m = 2 * ((n + m - 1) / 2) + 1 := by omega
    set s := (n + m - 1) / 2
    -- the derivative of `𝖯^m_n` at `0` is `G'(0)`
    have hw := hasDerivAt_one_sub_sq_rpow_half m h0
    simp only [mul_zero, neg_zero, zero_div, zero_mul] at hw
    have hprod := (hw.ofReal_comp).mul ((hG 0).hasDerivAt.comp_ofReal (z := 0))
    have hev' : (fun t : ℝ => ferrersP n m t) =ᶠ[𝓝 0]
        fun t : ℝ => (((1 - t ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * G t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) hFG
    have hd := (hasDerivAt_ferrersP_zero (n : ℂ) (m : ℂ)).congr_of_eventuallyEq hev'.symm
    have hu := hprod.unique hd
    simp only [Complex.ofReal_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.one_rpow, Complex.ofReal_one, one_mul] at hu
    have e1 : ((n : ℂ) - m + 1) / 2 = (r : ℂ) + 1 := by
      have : (n : ℂ) - m = ((n - m : ℕ) : ℂ) := by push_cast [Nat.cast_sub hmn]; ring
      rw [this, hr]; push_cast; ring
    have e2 : -((n : ℂ) + m) / 2 = ((1 / 2 - ((s + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      have : (n : ℂ) + m = ((n + m : ℕ) : ℂ) := by push_cast; ring
      rw [this, hs]; push_cast; ring
    rw [e1, e2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_ofReal,
      show ((2 : ℂ) ^ ((m : ℂ) + 1)) = ((2 ^ (m + 1) : ℝ) : ℂ) by norm_cast] at hu
    rw [hu]
    have key := neg_one_pow_mul_Gamma_half_sub_pos (s + 1)
    set C := Real.Gamma (1 / 2 - ((s + 1 : ℕ) : ℝ))
    rw [show -((2 ^ (m + 1) : ℝ) : ℂ) * (Real.sqrt π : ℂ) / ((r ! : ℂ) * (C : ℂ)) =
      ((-(2 ^ (m + 1)) * Real.sqrt π / (r ! * C)) : ℝ) by push_cast; ring, Complex.ofReal_re]
    have hf : (0 : ℝ) < r ! := by exact_mod_cast r.factorial_pos
    have hg : C ≠ 0 := by
      intro h; rw [h, mul_zero] at key; exact lt_irrefl _ key
    have : (-1 : ℝ) ^ s * (-(2 ^ (m + 1)) * Real.sqrt π / (r ! * C)) =
        2 ^ (m + 1) * Real.sqrt π * ((-1) ^ (s + 1) * C) / (r ! * C ^ 2) := by
      field_simp
      ring
    rw [this]
    have : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have : 0 < C ^ 2 := by positivity
    positivity

/-- **The Legendre limit** (DLMF 30.4.2): `𝖯s^m_n(x, 0) = 𝖯^m_n(x)` on `(-1, 1)`. -/
@[dlmf 30.4.E2]
theorem spheroidalPs_gamma_zero {n m : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (spheroidalPs n m x 0 : ℂ) = ferrersP n m x := by
  have hGf := isSpheroidalPsFactor_zero hmn (spheroidalEigenvalue_gamma_zero hmn)
  have hu := (existsUnique_isSpheroidalPsFactor hmn 0).unique (spheroidalPsFactor_spec hmn 0) hGf
  have hre := im_neg_one_pow_mul_iteratedDeriv_legendrePolynomialP n m x
  simp only [spheroidalPs]
  rw [hu, ferrersP_eq_rpow_mul_iteratedDeriv_legendrePolynomialP n m hx]
  push_cast
  congr 1
  exact Complex.ext (by simp) (by simp [hre])

/-- The entire factor agrees on the Frobenius disk with the regular solution multiplied by
its endpoint value, which is nonzero. -/
private theorem spheroidalPsFactor_frobenius {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    let L := spheroidalEigenvalue n m γ2
    let G := spheroidalPsFactor n m γ2
    G 1 ≠ 0 ∧ EqOn G (fun z => G 1 * frobeniusSolution m γ2 (shiftedEigenvalue m L) z)
      (Metric.ball 1 (5 / 3)) := by
  let L := spheroidalEigenvalue n m γ2
  let G := spheroidalPsFactor n m γ2
  let Y := frobeniusSolution m γ2 (shiftedEigenvalue m L)
  let U := Metric.ball (1 : ℂ) (5 / 3)
  have hG := spheroidalPsFactor_spec hmn γ2
  obtain ⟨hd, hs⟩ := isSpheroidalFactor_iff.1 hG.factor
  have hgn : G ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < 2 / (2 * n + 1) * (((n + m).factorial : ℝ) / (n - m).factorial) :=
      by positivity
    have hg₀ := hG.normalized
    change (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (G x).re ^ 2) = _ at hg₀
    have he : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (G x).re ^ 2) = 0 := by simp [h0]
    exact hpos.ne' (hg₀.symm.trans he)
  have hW : G 0 * deriv Y 0 = deriv G 0 * Y 0 :=
    isFactorSolution_wronskian_frobeniusSolution_zero hd hs
  have hY₁ (hY₀ : Y 0 = 0) : deriv Y 0 ≠ 0 := by
    have hY₀' : frobeniusSolutionReal m γ2 L 0 = 0 := by
      have he := congrArg Complex.re hY₀
      simpa only [Y, Complex.zero_re, frobeniusSolutionReal, Complex.ofReal_zero] using he
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm,
      deriv_frobeniusSolution_ofReal m γ2 L (by norm_num)]
    exact Complex.ofReal_ne_zero.mpr
      (frobeniusRealDeriv_ne_zero_of_frobeniusReal_eq_zero m γ2 L (by norm_num) hY₀')
  obtain ⟨c, h₀, h₁⟩ : ∃ c : ℂ, G 0 = c * Y 0 ∧ deriv G 0 = c * deriv Y 0 := by
    by_cases hY₀ : Y 0 = 0
    · have hG₀ : G 0 = 0 := by
        rw [hY₀, mul_zero] at hW
        exact (mul_eq_zero.mp hW).resolve_right (hY₁ hY₀)
      exact ⟨deriv G 0 / deriv Y 0, by simp [hG₀, hY₀],
        (div_mul_cancel₀ _ (hY₁ hY₀)).symm⟩
    · refine ⟨G 0 / Y 0, (div_mul_cancel₀ _ hY₀).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hY₀]
      exact hW.symm
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_mul] at h₀ h₁
    exact hgn (isFactorSolution_eq_zero_of_data_zero hd hs h₀ h₁)
  have hA : AnalyticOnNhd ℂ Y U := analyticOnNhd_frobeniusSolution m γ2 (shiftedEigenvalue m L)
  have hYa : AnalyticOnNhd ℂ (fun z => c * Y z) U := fun z hz => analyticAt_const.mul (hA z hz)
  have hGa : AnalyticOnNhd ℂ G U := fun z _ => hd.analyticAt z
  have hYs : IsFactorSolution m γ2 (shiftedEigenvalue m L) U (fun z => c * Y z) := by
    intro z hz
    have h := frobeniusSolution_isFactorSolution m γ2 (shiftedEigenvalue m L) z hz
    change (1 - z ^ 2) * deriv (deriv Y) z - 2 * ((m : ℂ) + 1) * z * deriv Y z +
      (shiftedEigenvalue m L + γ2 * (1 - z ^ 2)) * Y z = 0 at h
    simp only [deriv_const_mul_field']
    linear_combination c * h
  have hmem : (0 : ℂ) ∈ U := by simp [U]; norm_num
  have hlocal := isFactorSolution_eventuallyEq_of_eq_of_deriv_eq (Metric.isOpen_ball.mem_nhds hmem)
    (by norm_num) (hGa 0 hmem) (hYa 0 hmem) (fun z _ => hs z trivial) hYs h₀
    (by rw [deriv_const_mul_field']; exact h₁)
  have heq := hGa.eqOn_of_preconnected_of_eventuallyEq hYa (convex_ball _ _).isPreconnected
    hmem hlocal
  have he : G 1 = c := by
    have e := heq (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 5 / 3) : (1 : ℂ) ∈ U)
    simpa [Y, frobeniusSolution_one] using e
  -- unfold the `let` names of the statement so that `he` can rewrite `G 1`
  change G 1 ≠ 0 ∧ EqOn G (fun z => G 1 * Y z) U
  rw [he]
  exact ⟨hc, heq⟩

/-- The entire factor of `𝖯s^m_n(·, t)` normalized to `1` at `x = 1`, as a real function. -/
private noncomputable def normalizedPsFactor (n m : ℕ) (t x : ℝ) : ℝ :=
  (spheroidalPsFactor n m t x / spheroidalPsFactor n m t 1).re

/-- The derivative of the normalized entire factor `normalizedPsFactor`. -/
private noncomputable def normalizedPsFactorDeriv (n m : ℕ) (t x : ℝ) : ℝ :=
  (deriv (spheroidalPsFactor n m t) x / spheroidalPsFactor n m t 1).re

/-- The normalized entire factor has derivative `normalizedPsFactorDeriv`. -/
private theorem hasDerivAt_normalizedPsFactor {n m : ℕ} (hmn : m ≤ n) (t x : ℝ) :
    HasDerivAt (normalizedPsFactor n m t) (normalizedPsFactorDeriv n m t x) x :=
  ((((spheroidalPsFactor_spec hmn t).factor.differentiable) (x : ℂ)).hasDerivAt.div_const
    (spheroidalPsFactor n m t 1)).real_of_complex

/-- Points of `(-1/2, 3/2)` lie in the Frobenius disk `|z - 1| < 5/3`. -/
private theorem ofReal_mem_ball_one {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    (x : ℂ) ∈ Metric.ball (1 : ℂ) (5 / 3) := by
  rw [Metric.mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- On `(-1/2, 3/2)` the normalized entire factor is the real regular Frobenius solution at
`x = 1`. -/
private theorem normalizedPsFactor_eq_frobeniusSolutionReal {n m : ℕ} (hmn : m ≤ n) (t : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    normalizedPsFactor n m t x = frobeniusSolutionReal m t (spheroidalEigenvalue n m t) x := by
  have hGen := spheroidalPsFactor_frobenius hmn t
  rw [normalizedPsFactor, hGen.2 (ofReal_mem_ball_one hx), mul_div_cancel_left₀ _ hGen.1,
    frobeniusSolution_ofReal, ofReal_re]

/-- On `(-1/2, 3/2)` the derivative of the normalized entire factor is the derivative of the real
regular Frobenius solution at `x = 1`. -/
private theorem normalizedPsFactorDeriv_eq_frobeniusSolutionRealDeriv {n m : ℕ} (hmn : m ≤ n)
    (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    normalizedPsFactorDeriv n m t x =
      frobeniusSolutionRealDeriv m t (spheroidalEigenvalue n m t) x := by
  have hGen := spheroidalPsFactor_frobenius hmn t
  have he : spheroidalPsFactor n m t =ᶠ[𝓝 (x : ℂ)] (fun z => spheroidalPsFactor n m t 1 *
      frobeniusSolution m t (shiftedEigenvalue m (spheroidalEigenvalue n m t)) z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (ofReal_mem_ball_one hx)] with z hz
    exact hGen.2 hz
  have hD := he.deriv_eq
  rw [deriv_const_mul_field'] at hD
  rw [normalizedPsFactorDeriv, hD, mul_div_cancel_left₀ _ hGen.1]
  rfl

/-- Parity of the entire factor: `G(-z) = (-1)^{n-m} G(z)`. -/
private theorem spheroidalPsFactor_comp_neg {n m : ℕ} (hmn : m ≤ n) (t : ℝ) :
    (fun z => spheroidalPsFactor n m t (-z)) =
      fun z => (((-1 : ℝ) ^ (n - m) : ℝ) : ℂ) * spheroidalPsFactor n m t z := by
  have hg₀ := spheroidalPsFactor_spec hmn t
  have hu := (existsUnique_isSpheroidalPsFactor hmn t).unique
    (isSpheroidalPsFactor_reflect hg₀) hg₀
  funext z
  have he := congrFun hu (-z)
  simp only [neg_neg] at he
  simpa only [ofReal_pow, ofReal_neg, ofReal_one] using he.symm

/-- Parity of the normalized entire factor. -/
private theorem normalizedPsFactor_neg {n m : ℕ} (hmn : m ≤ n) (t x : ℝ) :
    normalizedPsFactor n m t (-x) = (-1) ^ (n - m) * normalizedPsFactor n m t x := by
  have he := congrFun (spheroidalPsFactor_comp_neg hmn t) (x : ℂ)
  simp only [normalizedPsFactor, ofReal_neg, he, mul_div_assoc, re_ofReal_mul]

/-- Parity of the derivative of the normalized entire factor. -/
private theorem normalizedPsFactorDeriv_neg {n m : ℕ} (hmn : m ≤ n) (t x : ℝ) :
    normalizedPsFactorDeriv n m t (-x) = -(-1) ^ (n - m) * normalizedPsFactorDeriv n m t x := by
  have he := congrFun (congrArg deriv (spheroidalPsFactor_comp_neg hmn t)) (x : ℂ)
  simp only [deriv_comp_neg, deriv_const_mul_field'] at he
  have he' : deriv (spheroidalPsFactor n m t) (-(x : ℂ)) =
      (-(((-1 : ℝ) ^ (n - m) : ℝ) : ℂ)) * deriv (spheroidalPsFactor n m t) x := by
    linear_combination -he
  rw [normalizedPsFactorDeriv, normalizedPsFactorDeriv, ofReal_neg, he', mul_div_assoc,
    ← ofReal_neg, re_ofReal_mul]

/-- The normalized entire factor and its derivative are jointly continuous in `(t, x)` on
`ℝ × (-3/2, 3/2)`: on `(-1/2, 3/2)` they are Frobenius solutions, and on `(-3/2, 1/2)` they
are obtained from these by reflection. -/
private theorem continuousOn_normalizedPsFactor {n m : ℕ} (hmn : m ≤ n) :
    ContinuousOn (Function.uncurry (normalizedPsFactor n m))
      ((univ : Set ℝ) ×ˢ Ioo (-3 / 2 : ℝ) (3 / 2)) ∧
    ContinuousOn (Function.uncurry (normalizedPsFactorDeriv n m))
      ((univ : Set ℝ) ×ˢ Ioo (-3 / 2 : ℝ) (3 / 2)) := by
  let L := spheroidalEigenvalue n m
  let s : ℝ := (-1 : ℝ) ^ (n - m)
  let Ur := Ioo (-1 / 2 : ℝ) (3 / 2)
  let Ul := Ioo (-3 / 2 : ℝ) (1 / 2)
  have hL : Continuous L := continuous_iff_continuousAt.2
    fun t => (analyticAt_spheroidalEigenvalue hmn t).continuousAt
  have hreflect (x : ℝ) (hx : x ∈ Ul) : -x ∈ Ur := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hYl (t x : ℝ) (hx : x ∈ Ul) :
      normalizedPsFactor n m t x = s * frobeniusSolutionReal m t (L t) (-x) := by
    rw [← normalizedPsFactor_eq_frobeniusSolutionReal hmn t (hreflect x hx),
      ← normalizedPsFactor_neg hmn, neg_neg]
  have hY'l (t x : ℝ) (hx : x ∈ Ul) :
      normalizedPsFactorDeriv n m t x = -s * frobeniusSolutionRealDeriv m t (L t) (-x) := by
    rw [← normalizedPsFactorDeriv_eq_frobeniusSolutionRealDeriv hmn t (hreflect x hx),
      ← normalizedPsFactorDeriv_neg hmn, neg_neg]
  have hcover : ((univ : Set ℝ) ×ˢ Ur) ∪ ((univ : Set ℝ) ×ˢ Ul) =
      (univ : Set ℝ) ×ˢ Ioo (-3 / 2 : ℝ) (3 / 2) := by
    ext ⟨t, x⟩
    simp only [mem_union, mem_prod, mem_univ, true_and, Ur, Ul, mem_Ioo]
    constructor
    · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro h
      by_cases hx : 0 ≤ x
      · exact Or.inl ⟨by linarith, h.2⟩
      · exact Or.inr ⟨h.1, by linarith⟩
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, L p.1, p.2)) (univ ×ˢ Ur)
      ((univ : Set ℝ) ×ˢ (univ : Set ℝ) ×ˢ Ur) := fun p hp => ⟨mem_univ _, mem_univ _, hp.2⟩
  have hmapsN : MapsTo (fun p : ℝ × ℝ => (p.1, L p.1, -p.2)) (univ ×ˢ Ul)
      ((univ : Set ℝ) ×ˢ (univ : Set ℝ) ×ˢ Ur) :=
    fun p hp => ⟨mem_univ _, mem_univ _, hreflect _ hp.2⟩
  have hcont : Continuous fun p : ℝ × ℝ => (p.1, L p.1, p.2) :=
    continuous_fst.prodMk ((hL.comp continuous_fst).prodMk continuous_snd)
  have hcontN : Continuous fun p : ℝ × ℝ => (p.1, L p.1, -p.2) :=
    continuous_fst.prodMk ((hL.comp continuous_fst).prodMk continuous_snd.neg)
  obtain ⟨hFc, hF'c⟩ := continuousOn_frobeniusReal_and_deriv_joint m
  rw [← hcover, continuousOn_union_iff_of_isOpen (isOpen_univ.prod isOpen_Ioo)
    (isOpen_univ.prod isOpen_Ioo), continuousOn_union_iff_of_isOpen
    (isOpen_univ.prod isOpen_Ioo) (isOpen_univ.prod isOpen_Ioo)]
  exact ⟨⟨(hFc.comp hcont.continuousOn hmaps).congr (fun p hp =>
      normalizedPsFactor_eq_frobeniusSolutionReal hmn p.1 hp.2),
    ((hFc.comp hcontN.continuousOn hmapsN).const_mul s).congr (fun p hp => hYl p.1 p.2 hp.2)⟩,
    ⟨(hF'c.comp hcont.continuousOn hmaps).congr (fun p hp =>
      normalizedPsFactorDeriv_eq_frobeniusSolutionRealDeriv hmn p.1 hp.2),
    ((hF'c.comp hcontN.continuousOn hmapsN).const_mul (-s)).congr
      (fun p hp => hY'l p.1 p.2 hp.2)⟩⟩

/-- The zeros of the normalized entire factor in `(-3/2, 3/2)` are simple. -/
private theorem normalizedPsFactorDeriv_ne_zero {n m : ℕ} (hmn : m ≤ n) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) (h0 : normalizedPsFactor n m t x = 0) :
    normalizedPsFactorDeriv n m t x ≠ 0 := by
  have hr (y : ℝ) (hy : y ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (h0 : normalizedPsFactor n m t y = 0) :
      normalizedPsFactorDeriv n m t y ≠ 0 := by
    rw [normalizedPsFactorDeriv_eq_frobeniusSolutionRealDeriv hmn t hy]
    rw [normalizedPsFactor_eq_frobeniusSolutionReal hmn t hy] at h0
    exact frobeniusRealDeriv_ne_zero_of_frobeniusReal_eq_zero m t _ hy h0
  by_cases h : 0 ≤ x
  · exact hr x ⟨by linarith, hx.2⟩ h0
  · have hn : normalizedPsFactor n m t (-x) = 0 := by rw [normalizedPsFactor_neg hmn, h0, mul_zero]
    have hd := hr (-x) ⟨by linarith, by linarith [hx.1]⟩ hn
    rw [normalizedPsFactorDeriv_neg hmn] at hd
    exact right_ne_zero_of_mul hd

/-- The normalized entire factor does not vanish at the endpoints `x = ±1`. -/
private theorem normalizedPsFactor_endpoints_ne_zero {n m : ℕ} (hmn : m ≤ n) (t : ℝ) :
    normalizedPsFactor n m t (-1) ≠ 0 ∧ normalizedPsFactor n m t 1 ≠ 0 := by
  have hright : normalizedPsFactor n m t 1 = 1 := by
    rw [normalizedPsFactor_eq_frobeniusSolutionReal hmn t (by norm_num), frobeniusReal_one]
  rw [normalizedPsFactor_neg hmn, hright, mul_one]
  exact ⟨pow_ne_zero _ (by norm_num), one_ne_zero⟩

/-- The zeros of `𝖯s^m_n(·, t)` in `(-1, 1)` are the zeros of the normalized entire factor in
`[-1, 1]`. -/
private theorem zeros_spheroidalPs_eq {n m : ℕ} (hmn : m ≤ n) (t : ℝ) :
    {x ∈ Ioo (-1 : ℝ) 1 | spheroidalPs n m x t = 0} =
      {x | x ∈ Icc (-1 : ℝ) 1 ∧ normalizedPsFactor n m t x = 0} := by
  have hEnds := normalizedPsFactor_endpoints_ne_zero hmn t
  ext x
  have hleft (hx : x ∈ Ioo (-1 : ℝ) 1) :
      spheroidalPs n m x t = 0 ↔ normalizedPsFactor n m t x = 0 := by
    have hp : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs := spheroidalPsFactor_spec hmn t
    have hx' : ((spheroidalPsFactor n m t x).re : ℂ) = spheroidalPsFactor n m t x :=
      Complex.ext rfl (by simpa using (hs.real x).symm)
    have h₁' : ((spheroidalPsFactor n m t 1).re : ℂ) = spheroidalPsFactor n m t 1 :=
      Complex.ext rfl (by simpa using (hs.real 1).symm)
    rw [show normalizedPsFactor n m t x =
        (spheroidalPsFactor n m t x).re / (spheroidalPsFactor n m t 1).re by
      rw [normalizedPsFactor, ← hx', ← h₁', ← ofReal_div]
      simp only [ofReal_re]]
    have hnz : (spheroidalPsFactor n m t 1).re ≠ 0 := by
      intro h
      apply (spheroidalPsFactor_frobenius hmn t).1
      rw [← h₁', h, ofReal_zero]
    simp only [spheroidalPs, mul_eq_zero, div_eq_zero_iff, (Real.rpow_pos_of_pos hp _).ne',
      hnz, false_or, or_false]
  constructor
  · rintro ⟨hx, hx₀⟩
    exact ⟨Ioo_subset_Icc_self hx, (hleft hx).1 hx₀⟩
  · rintro ⟨hx, hx₀⟩
    have hv : x ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (fun h => hEnds.1 (h ▸ hx₀)),
      lt_of_le_of_ne hx.2 (fun h => hEnds.2 (h ▸ hx₀))⟩
    exact ⟨hv, (hleft hv).2 hx₀⟩

/-- At `γ² = 0` the normalized entire factor vanishes in `(-3/2, 3/2)` exactly where the
Gegenbauer polynomial `C^{(m+1/2)}_{n-m}` does. -/
private theorem normalizedPsFactor_zero_eq_zero_iff {n m : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    normalizedPsFactor n m 0 x = 0 ↔
      ultrasphericalPolynomial (((m : ℝ) + 1 / 2 : ℝ) : ℂ) (n - m) x = 0 := by
  let k := n - m
  let a : ℝ := (m : ℝ) + 1 / 2
  let P := ultrasphericalPolynomial (a : ℂ) k
  have hac : (a : ℂ) = (m : ℂ) + 1 / 2 := by dsimp [a]; push_cast; ring
  have hCoeff : shiftedEigenvalue m (spheroidalEigenvalue n m 0) =
      (k : ℂ) * ((k : ℂ) + 2 * m + 1) := by
    dsimp only [shiftedEigenvalue]
    rw [spheroidalEigenvalue_gamma_zero hmn]
    push_cast
    rw [show (k : ℂ) = (n : ℂ) - m from Nat.cast_sub hmn]
    ring
  have hYp (x : ℝ) (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
      normalizedPsFactor n m 0 x = 0 ↔ P x = 0 := by
    rw [normalizedPsFactor_eq_frobeniusSolutionReal hmn 0 hx]
    have he : (frobeniusSolutionReal m 0 (spheroidalEigenvalue n m 0) x : ℂ) = P x / P 1 := by
      rw [← frobeniusSolution_ofReal, ofReal_zero, hCoeff]
      dsimp only [P]
      rw [hac]
      exact frobeniusSolution_zero_eq_normalized_ultraspherical m k x
    have hne : P 1 ≠ 0 := by
      have h : 1 = P 1 / P 1 := by
        have h := frobeniusSolution_zero_eq_normalized_ultraspherical m k 1
        rwa [frobeniusSolution_one, ← hac] at h
      intro h0
      rw [h0, div_zero] at h
      exact one_ne_zero h
    rw [← ofReal_eq_zero, he, div_eq_zero_iff]
    exact or_iff_left hne
  by_cases h : 0 ≤ x
  · exact hYp x ⟨by linarith, hx.2⟩
  · have hnx : -x ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith [hx.1]⟩
    have hleft := normalizedPsFactor_neg hmn 0 (-x)
    rw [neg_neg] at hleft
    rw [hleft, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)), hYp (-x) hnx]
    dsimp only [P]
    have hap : -1 / 2 < (a : ℂ).re := by rw [ofReal_re]; dsimp [a]; linarith
    rw [ofReal_neg, ultrasphericalPolynomial_reflection hap, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ (by norm_num))

/-- At `γ² = 0` the normalized entire factor has exactly `n - m` zeros in `[-1, 1]`: those of the
Gegenbauer polynomial `C^{(m+1/2)}_{n-m}`. -/
private theorem ncard_zeros_normalizedPsFactor_zero {n m : ℕ} (hmn : m ≤ n) :
    {x | x ∈ Icc (-1 : ℝ) 1 ∧ normalizedPsFactor n m 0 x = 0}.ncard = n - m := by
  have ha : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hIncl : Icc (-1 : ℝ) 1 ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨r, hr, hri, hroot⟩ := ultrasphericalPolynomial_zeros_Ioo
    (by linarith : -1 / 2 < (m : ℝ) + 1 / 2) ha.ne' (n - m)
  have hSet : {x | x ∈ Icc (-1 : ℝ) 1 ∧ normalizedPsFactor n m 0 x = 0} = range r := by
    ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      obtain ⟨i, hi⟩ :=
        (hroot (x : ℂ)).1 ((normalizedPsFactor_zero_eq_zero_iff hmn (hIncl hx)).1 hx₀)
      exact ⟨i, (ofReal_injective hi).symm⟩
    · rintro ⟨i, rfl⟩
      have hx := Ioo_subset_Icc_self (hri i)
      exact ⟨hx, (normalizedPsFactor_zero_eq_zero_iff hmn (hIncl hx)).2
        ((hroot (r i : ℂ)).2 ⟨i, rfl⟩)⟩
  rw [hSet, ncard_range_of_injective hr.injective, Nat.card_fin]

/-- **Zeros** (DLMF §30.4(ii)): `𝖯s^m_n(x, γ²)` has exactly `n - m` zeros in `-1 < x < 1`. -/
@[dlmf 30.4.ii]
theorem ncard_zeros_spheroidalPs {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    {x ∈ Ioo (-1 : ℝ) 1 | spheroidalPs n m x γ2 = 0}.ncard = n - m := by
  -- The zero count of the normalized factor is invariant under deformation of `γ²` (Sturm).
  have hIncl : Icc (-1 : ℝ) 1 ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hn := ODE.SturmDeformation.ncard_eq_of_isPreconnected
    (Y := normalizedPsFactor n m) (Y' := normalizedPsFactorDeriv n m) (Λ := univ)
    (U := Ioo (-3 / 2 : ℝ) (3 / 2)) isOpen_univ isOpen_Ioo hIncl
    (continuousOn_normalizedPsFactor hmn).1 (continuousOn_normalizedPsFactor hmn).2
    (fun t _ x _ => hasDerivAt_normalizedPsFactor hmn t x)
    (fun t _ x hx => normalizedPsFactorDeriv_ne_zero hmn t hx) isPreconnected_univ
    (subset_univ (univ : Set ℝ)) (fun t _ => normalizedPsFactor_endpoints_ne_zero hmn t)
    (mem_univ γ2) (mem_univ 0)
  rw [zeros_spheroidalPs_eq hmn γ2, hn, ncard_zeros_normalizedPsFactor_zero hmn]

/-! ### Power series (§30.4(iii)) -/

/-- **The power series** (DLMF 30.4.4): `𝖯s^m_n(x, γ²) = (1-x²)^{m/2} ∑ g_k x^k` for
`-1 ≤ x ≤ 1`, with `g_k = g^{(k)}(0)/k!` the Taylor coefficients of the entire factor (stronger
than DLMF: the series converges for all real `x`, the identity being meaningful on `[-1, 1]`).
Proved from the Taylor series of entire functions. -/
@[dlmf 30.4.E4]
theorem hasSum_spheroidalPs {n m : ℕ} (hmn : m ≤ n) (γ2 x : ℝ) :
    HasSum (fun k => (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        ((iteratedDeriv k (spheroidalPsFactor n m γ2) 0).re / k ! * x ^ k))
      (spheroidalPs n m x γ2) := by
  have hG := (spheroidalPsFactor_spec hmn γ2).factor.differentiable
  have h := Complex.hasSum_taylorSeries_of_entire hG 0 (x : ℂ)
  have hre := Complex.hasSum_re h
  refine HasSum.mul_left _ ?_
  convert hre using 1
  funext k
  simp only [sub_zero, smul_eq_mul]
  rw [show ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) by push_cast; rfl,
    show ((k ! : ℂ)⁻¹) = (((k ! : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- **The recurrence** (DLMF 30.4.5): the coefficients `g_k` of 30.4.4 satisfy
`α_k g_{k+2} + (β_k - λ^m_n(γ²)) g_k + γ_k g_{k-2} = 0` with `α_k, β_k, γ_k` from 30.3.6 and
`g_{-1} = g_{-2} = 0`, and `g_k = 0` for `k` of the parity opposite to `n - m`. -/
@[dlmf 30.4.E5]
theorem spheroidalPs_coeff_recurrence {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    let g : ℕ → ℝ := fun k => (iteratedDeriv k (spheroidalPsFactor n m γ2) 0).re / (k ! : ℝ)
    (∀ k : ℕ, spheroidalPowerAlpha m γ2 k * g (k + 2) +
        (spheroidalPowerBeta m γ2 k - spheroidalEigenvalue n m γ2) * g k +
          (if 2 ≤ k then spheroidalPowerGamma m γ2 k * g (k - 2) else 0) = 0) ∧
      ∀ k : ℕ, (k + (n - m)) % 2 = 1 → g k = 0 := by
  intro g
  have hG := spheroidalPsFactor_spec hmn γ2
  set G := spheroidalPsFactor n m γ2
  have hre : ∀ j, iteratedDeriv j G 0 = ((iteratedDeriv j G 0).re : ℂ) := fun j =>
    Complex.ext (by simp) (by simpa using
      (im_iteratedDeriv_ofReal_eq_zero hG.factor.differentiable hG.real j).2 0)
  constructor
  · intro k
    have h := isSpheroidalFactor_iteratedDeriv_recurrence hG.factor k
    rw [hre (k + 2), hre k, hre (k - 2)] at h
    set a : ℕ → ℝ := fun j => (iteratedDeriv j G 0).re
    have h' : a (k + 2) - ((k : ℝ) * (k - 1 : ℕ) + 2 * ((m : ℝ) + 1) * k -
        (spheroidalEigenvalue n m γ2 - m * ((m : ℝ) + 1) + γ2)) * a k -
        γ2 * ((k : ℝ) * (k - 1 : ℕ) * a (k - 2)) = 0 := by exact_mod_cast h
    simp only [g, spheroidalPowerAlpha, spheroidalPowerBeta, spheroidalPowerGamma]
    change -((k : ℝ) + 1) * ((k : ℝ) + 2) * (a (k + 2) / ((k + 2) ! : ℝ)) +
      (((m : ℝ) + k) * ((m : ℝ) + k + 1) - γ2 - spheroidalEigenvalue n m γ2) * (a k / (k ! : ℝ)) +
      (if 2 ≤ k then γ2 * (a (k - 2) / ((k - 2) ! : ℝ)) else 0) = 0
    have hf2 : ((k + 2) ! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * k ! := by
      push_cast [Nat.factorial_succ]; ring
    rw [hf2]
    rcases k with _ | _ | j
    · norm_num at h' ⊢; field_simp; linear_combination -h'
    · norm_num at h' ⊢; field_simp; linear_combination -h'
    · simp only [show 2 ≤ j + 2 from by omega, ↓reduceIte, Nat.add_sub_cancel] at h' ⊢
      have hf : ((j + 2) ! : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) * j ! := by
        push_cast [Nat.factorial_succ]; ring
      rw [hf]
      push_cast at h' ⊢
      field_simp
      linear_combination -h'
  · intro k hk
    have hu := (existsUnique_isSpheroidalPsFactor hmn γ2).unique
      (isSpheroidalPsFactor_reflect hG) hG
    have h1 := congrArg (fun F => iteratedDeriv k F 0) hu
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
      ← mul_assoc, ← pow_add] at h1
    have hodd : Odd (n - m + k) := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at h1
    have h0 : iteratedDeriv k G 0 = 0 := by linear_combination -h1 / 2
    -- expose the real part of the Taylor coefficient as a quotient
    show (iteratedDeriv k G 0).re / (k ! : ℝ) = 0
    rw [h0, Complex.zero_re, zero_div]

/-! ### Orthogonality and expansions (§30.4(iv)) -/

/-- The real form along `ℝ` of the factor equation, for a factor real on `ℝ`. -/
private lemma isSpheroidalFactor_re_ode {m : ℕ} {γ2 lam : ℝ} {g : ℂ → ℂ}
    (hF : IsSpheroidalFactor m γ2 lam g)
    (hreal : ∀ x : ℝ, (g x).im = 0) (x : ℝ) :
    (1 - x ^ 2) * (deriv (deriv g) x).re - 2 * ((m : ℝ) + 1) * x * (deriv g x).re +
      (lam - m * ((m : ℝ) + 1) + γ2 * (1 - x ^ 2)) * (g x).re = 0 := by
  have hd := hF.differentiable
  have h0 := im_iteratedDeriv_ofReal_eq_zero hd hreal
  have e0 : g x = ((g x).re : ℂ) := Complex.ext (by simp) (by simp [hreal])
  have e1 : deriv g x = ((deriv g x).re : ℂ) :=
    Complex.ext (by simp) (by simpa using (h0 1).2 x)
  have e2 : deriv (deriv g) x = ((deriv (deriv g) x).re : ℂ) := by
    have := (h0 2).2 x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    exact Complex.ext (by simp) (by simpa using this)
  have h := hF.ode x
  rw [e0, e1, e2] at h
  exact_mod_cast h

/-- Green's identity for two factors: the derivative of
`(1-x²)^{m+1} (G₁ G₂' - G₂ G₁')` is
`(1-x²)^m ((λ₁ - λ₂) + (t₁ - t₂)(1-x²)) G₁ G₂`. -/
private lemma isSpheroidalFactor_hasDerivAt_wronskian_params
    {m : ℕ} {t₁ t₂ l1 l2 : ℝ} {g1 g2 : ℂ → ℂ}
    (h1 : IsSpheroidalFactor m t₁ l1 g1) (h2 : IsSpheroidalFactor m t₂ l2 g2)
    (r1 : ∀ x : ℝ, (g1 x).im = 0) (r2 : ∀ x : ℝ, (g2 x).im = 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (m + 1) *
        ((g1 x).re * (deriv g2 x).re - (g2 x).re * (deriv g1 x).re))
      ((1 - x ^ 2) ^ m * ((l1 - l2) + (t₁ - t₂) * (1 - x ^ 2)) * (g1 x).re * (g2 x).re) x := by
  have d1 := h1.differentiable
  have d2 := h2.differentiable
  have d1' := d1.deriv
  have d2' := d2.deriv
  have hq : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-(2 * x))) x := by
    refine (((hasDerivAt_pow 2 x).const_sub 1).pow (m + 1)).congr_deriv ?_
    simp
  have := hq.mul ((((d1 x).hasDerivAt.real_of_complex).mul
      ((d2' x).hasDerivAt.real_of_complex)).sub
    (((d2 x).hasDerivAt.real_of_complex).mul ((d1' x).hasDerivAt.real_of_complex)))
  refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · have e1 := isSpheroidalFactor_re_ode h1 r1 x
    have e2 := isSpheroidalFactor_re_ode h2 r2 x
    simp only [Pi.mul_apply, Pi.sub_apply]
    push_cast
    linear_combination (1 - x ^ 2) ^ m * ((g1 x).re * e2 - (g2 x).re * e1)
  · exact Filter.Eventually.of_forall fun t => by simp only [Pi.mul_apply, Pi.sub_apply]

/-- For the same coupling, the spectral difference is the only term in Green's formula. -/
private lemma isSpheroidalFactor_hasDerivAt_wronskian {m : ℕ} {γ2 l1 l2 : ℝ} {g1 g2 : ℂ → ℂ}
    (h1 : IsSpheroidalFactor m γ2 l1 g1) (h2 : IsSpheroidalFactor m γ2 l2 g2)
    (r1 : ∀ x : ℝ, (g1 x).im = 0) (r2 : ∀ x : ℝ, (g2 x).im = 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (m + 1) *
        ((g1 x).re * (deriv g2 x).re - (g2 x).re * (deriv g1 x).re))
      ((1 - x ^ 2) ^ m * (l1 - l2) * (g1 x).re * (g2 x).re) x := by
  simpa only [sub_self, zero_mul, add_zero] using
    isSpheroidalFactor_hasDerivAt_wronskian_params h1 h2 r1 r2 x

/-- **Orthogonality** (DLMF 30.4.6): `∫_{-1}^1 𝖯s^m_k 𝖯s^m_n dx = 0` for `k ≠ n`; the case
`k = n` is 30.4.1 (`integral_spheroidalPs_sq`). -/
@[dlmf 30.4.E6]
theorem integral_spheroidalPs_mul {k n m : ℕ} (hmk : m ≤ k) (hmn : m ≤ n) (hkn : k ≠ n)
    (γ2 : ℝ) : ∫ x in (-1 : ℝ)..1, spheroidalPs k m x γ2 * spheroidalPs n m x γ2 = 0 := by
  have hk := spheroidalPsFactor_spec hmk γ2
  have hn := spheroidalPsFactor_spec hmn γ2
  have hne : spheroidalEigenvalue k m γ2 ≠ spheroidalEigenvalue n m γ2 := by
    intro he
    have a := (spheroidalEigenvalue_spec hmk γ2).2
    have b := (spheroidalEigenvalue_spec hmn γ2).2
    rw [he, b] at a
    have : n - m = k - m := by exact_mod_cast a
    omega
  set G1 := spheroidalPsFactor k m γ2
  set G2 := spheroidalPsFactor n m γ2
  have hW := isSpheroidalFactor_hasDerivAt_wronskian hk.factor hn.factor hk.real hn.real
  have hint : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ m *
      (spheroidalEigenvalue k m γ2 - spheroidalEigenvalue n m γ2) * (G1 x).re * (G2 x).re)
      volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    have c1 : Continuous fun x : ℝ => (G1 x).re :=
      Complex.continuous_re.comp (hk.factor.differentiable.continuous.comp
        Complex.continuous_ofReal)
    have c2 : Continuous fun x : ℝ => (G2 x).re :=
      Complex.continuous_re.comp (hn.factor.differentiable.continuous.comp
        Complex.continuous_ofReal)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x) hint
  norm_num at hftc
  have h0 : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (G1 x).re * (G2 x).re = 0 := by
    have : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m *
        (spheroidalEigenvalue k m γ2 - spheroidalEigenvalue n m γ2) * (G1 x).re * (G2 x).re =
        (spheroidalEigenvalue k m γ2 - spheroidalEigenvalue n m γ2) *
          ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (G1 x).re * (G2 x).re := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [this] at hftc
    rcases mul_eq_zero.mp hftc with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  rw [← h0]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [spheroidalPs]
  rw [show (1 - x ^ 2) ^ m = (1 - x ^ 2) ^ ((m : ℝ) / 2) * (1 - x ^ 2) ^ ((m : ℝ) / 2) by
    rw [← sq, ← Real.rpow_mul_natCast h0, ← Real.rpow_natCast]
    congr 1; push_cast; ring]
  ring

/-- **Orthogonality relation** (DLMF 30.4.6) with the Kronecker delta, from 30.4.1 and the case
`k ≠ n`. -/
@[dlmf 30.4.E6]
theorem integral_spheroidalPs_mul_eq {k n m : ℕ} (hmk : m ≤ k) (hmn : m ≤ n) (γ2 : ℝ) :
    ∫ x in (-1 : ℝ)..1, spheroidalPs k m x γ2 * spheroidalPs n m x γ2 =
      if k = n then 2 / (2 * n + 1) * (((n + m).factorial : ℝ) / (n - m).factorial) else 0 := by
  split_ifs with h
  · subst h; simp_rw [← sq]; exact integral_spheroidalPs_sq hmn γ2
  · exact integral_spheroidalPs_mul hmk hmn h γ2

/-- The normalized spheroidal modes are orthonormal in the angular Hilbert space. -/
private theorem orthonormal_angularMode (m : ℕ) (t : ℝ) : Orthonormal ℝ (angularMode m t) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_angularMode, integral_spheroidalPs_mul_eq (Nat.le_add_right m j)
    (Nat.le_add_right m k)]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left (rfl : m + j = m + j), ite_eq_left (rfl : j = j)]
    change (Real.sqrt (angularModeNormSq m j))⁻¹ * (Real.sqrt (angularModeNormSq m j))⁻¹ *
      angularModeNormSq m j = 1
    rw [← sq, inv_pow, Real.sq_sqrt (angularModeNormSq_pos m j).le,
      inv_mul_cancel₀ (angularModeNormSq_pos m j).ne']
  · simp [h]

/-- At zero coupling, the entire factor is a nonzero multiple of an ultraspherical polynomial. -/
private theorem exists_spheroidalPsFactor_zero_eq_mul_ultraspherical (m j : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ, (spheroidalPsFactor (m + j) m 0 x).re =
      c * (ultrasphericalRealPolynomial ((m : ℝ) + 1 / 2) j).eval x := by
  let a := (m : ℝ) + 1 / 2
  let C := ultrasphericalPolynomial (a : ℂ) j
  let P := ultrasphericalRealPolynomial a j
  let G := spheroidalPsFactor (m + j) m 0
  have ha : 0 < a := by dsimp only [a]; positivity
  have hac : (a : ℂ) = (m : ℂ) + 1 / 2 := by dsimp only [a]; push_cast; ring
  have hL : shiftedEigenvalue m (spheroidalEigenvalue (m + j) m 0) =
      (j : ℂ) * ((j : ℂ) + 2 * m + 1) := by
    rw [spheroidalEigenvalue_gamma_zero (Nat.le_add_right m j), shiftedEigenvalue]
    push_cast
    ring
  have hF (z : ℂ) :
      frobeniusSolution m 0 (shiftedEigenvalue m (spheroidalEigenvalue (m + j) m 0)) z =
        C z / C 1 := by
    rw [hL, frobeniusSolution_zero_eq_normalized_ultraspherical]
    simp only [C, hac]
  have hC₁ : C 1 ≠ 0 := by
    intro he
    have := hF 1
    rw [frobeniusSolution_one, he, zero_div] at this
    exact one_ne_zero this
  have hCP (x : ℝ) : ((P.eval x : ℝ) : ℂ) = C x :=
    eval_ultrasphericalRealPolynomial (lam := a) (by linarith only [ha]) j x
  have hP₁ : P.eval 1 ≠ 0 := by
    intro he
    apply hC₁
    simpa [he] using (hCP 1).symm
  obtain ⟨hG₁, hlocal⟩ := spheroidalPsFactor_frobenius (Nat.le_add_right m j) 0
  have hspec := spheroidalPsFactor_spec (Nat.le_add_right m j) 0
  have hGa : AnalyticOnNhd ℂ G univ := fun z _ => hspec.factor.differentiable.analyticAt z
  have hCa : AnalyticOnNhd ℂ (fun z => G 1 * (C z / C 1)) univ := fun z hz => by
    have hc := analyticOnNhd_ultrasphericalPolynomial (a : ℂ) j z hz
    exact analyticAt_const.mul (hc.div_const (c := C 1))
  have hG : G = fun z => G 1 * (C z / C 1) := hGa.eq_of_eventuallyEq hCa (by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 5 / 3) : (1 : ℂ) ∈ Metric.ball 1 (5 / 3))]
      with z hz
    have he := hlocal hz
    change G z = G 1 *
      frobeniusSolution m 0 (shiftedEigenvalue m (spheroidalEigenvalue (m + j) m 0)) z at he
    rwa [hF] at he)
  have hcast : ((G 1).re : ℂ) = G 1 := Complex.ext rfl (by simpa using (hspec.real 1).symm)
  have hG₁' : (G 1).re ≠ 0 := by
    intro he
    exact hG₁ (by simpa only [he, Complex.ofReal_zero] using hcast.symm)
  refine ⟨(G 1).re / P.eval 1, div_ne_zero hG₁' hP₁, fun x => ?_⟩
  have he := congrFun hG (x : ℂ)
  rw [← hcast, ← hCP x, ← Complex.ofReal_one, ← hCP 1, ← Complex.ofReal_div,
    ← Complex.ofReal_mul] at he
  -- unfold the normalized polynomial to the values of the entire factor
  change (G x).re = _
  rw [he, Complex.ofReal_re, Complex.ofReal_one]
  change (G 1).re * (P.eval x / P.eval 1) = ((G 1).re / P.eval 1) * P.eval x
  ring

/-- The Legendre modes at a fixed order form a Hilbert basis. -/
private def angularLegendreBasis (m : ℕ) : HilbertBasis ℕ ℝ AngularL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_angularMode m 0) (by
    rw [eq_bot_iff]
    intro f hf
    have hinner (j : ℕ) : ⟪angularMode m 0 j, f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self j)) hf
    have hmom (j : ℕ) : ∫ x in (-1 : ℝ)..1,
      (angularWeight m x * f x) *
        (ultrasphericalRealPolynomial ((m : ℝ) + 1 / 2) j).eval x = 0 := by
      obtain ⟨c, hc, h⟩ := exists_spheroidalPsFactor_zero_eq_mul_ultraspherical m j
      let d := (Real.sqrt (angularModeNormSq m j))⁻¹ * c
      have hd : d ≠ 0 := mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr
        (angularModeNormSq_pos m j)).ne') hc
      suffices he : ⟪angularMode m 0 j, f⟫_ℝ = d * ∫ x in (-1 : ℝ)..1,
        (angularWeight m x * f x) * (ultrasphericalRealPolynomial ((m : ℝ) + 1 / 2) j).eval x by
        exact (mul_eq_zero.mp (he.symm.trans (hinner j))).resolve_left hd
      rw [L2.inner_def, ← integral_angularMeasure, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_angularMode m 0 j] with x hx
      rw [Real.inner_apply, hx, spheroidalPs_def, h x]
      dsimp only [angularWeight, d]
      ring
    have hz := ae_eq_zero_of_angular_ultraspherical_moments m (Lp.memLp f) hmom
    rw [Submodule.mem_bot]
    have h0 : ⇑(0 : AngularL2) =ᵐ[angularMeasure] (0 : ℝ → ℝ) := Lp.coeFn_zero ℝ 2 angularMeasure
    exact Lp.ext (hz.trans h0.symm))

/-- The Legendre basis consists of the zero-parameter angular modes. -/
private theorem angularLegendreBasis_apply (m j : ℕ) :
    angularLegendreBasis m j = angularMode m 0 j := by
  simp [angularLegendreBasis]

/-- Green's formula for one Legendre mode and one spheroidal mode. -/
private theorem angularMode_cross_green (m j k : ℕ) (t : ℝ) :
    (spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m t) *
        ⟪angularMode m 0 j, angularMode m t k⟫_ℝ =
      t * ⟪angularMode m 0 j, angularPotentialMul (angularMode m t k)⟫_ℝ := by
  let l := spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m t
  let P (x : ℝ) := spheroidalPs (m + j) m x 0 * spheroidalPs (m + k) m x t
  let G := spheroidalPsFactor (m + j) m 0
  let H := spheroidalPsFactor (m + k) m t
  let A (x : ℝ) := (1 - x ^ 2) ^ m * (l - t * (1 - x ^ 2)) * (G x).re * (H x).re
  have hG := spheroidalPsFactor_spec (Nat.le_add_right m j) 0
  have hH := spheroidalPsFactor_spec (Nat.le_add_right m k) t
  have hAi : IntervalIntegrable A volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    have hGc : Continuous fun x : ℝ => (G x).re :=
      Complex.continuous_re.comp (hG.factor.differentiable.continuous.comp continuous_ofReal)
    have hHc : Continuous fun x : ℝ => (H x).re :=
      Complex.continuous_re.comp (hH.factor.differentiable.continuous.comp continuous_ofReal)
    fun_prop
  have hW := isSpheroidalFactor_hasDerivAt_wronskian_params
    hG.factor hH.factor hG.real hH.real
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hW x).congr_deriv (by dsimp only [A, l, G, H]; ring)) hAi
  norm_num at hA
  have hP : Continuous P :=
    (continuous_angularSpheroidalMode m j 0).mul (continuous_angularSpheroidalMode m k t)
  have h1 : IntervalIntegrable (fun x => l * P x) volume (-1) 1 :=
    (continuous_const.mul hP).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => t * ((1 - x ^ 2) * P x)) volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ => t * ((1 - x ^ 2) * P x)).intervalIntegrable _ _
  have hId : l * (∫ x in (-1 : ℝ)..1, P x) = t * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * P x := by
    rw [← sub_eq_zero, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h1 h2, ← hA]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hp : P x = (1 - x ^ 2) ^ m * (G x).re * (H x).re := by
      change angularWeight m x * (G x).re * (angularWeight m x * (H x).re) = _
      rw [← angularWeight_sq m hx]
      ring
    change l * P x - t * ((1 - x ^ 2) * P x) = A x
    rw [hp]
    dsimp only [A]
    ring
  rw [inner_angularMode, inner_angularMode_potential]
  change l * (_ * (∫ x in (-1 : ℝ)..1, P x)) =
    t * (_ * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * P x)
  rw [mul_left_comm l, mul_left_comm t, hId]

/-- For distinct indices the uncoupled eigenvalues differ by at least the central index. -/
private theorem le_abs_spheroidalEigenvalue_zero_sub (m k j : ℕ) (hne : j ≠ k) :
    (k : ℝ) ≤ |spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m 0| := by
  have he : spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m 0 =
      ((j : ℝ) - k) * ((j : ℝ) + k + 2 * m + 1) := by
    rw [spheroidalEigenvalue_gamma_zero (Nat.le_add_right m j),
      spheroidalEigenvalue_gamma_zero (Nat.le_add_right m k)]
    push_cast
    ring
  have hn : (k : ℝ) ≤ (j : ℝ) + k + 2 * m + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]
  have hn₀ := (Nat.cast_nonneg (α := ℝ) k).trans hn
  have hjk : 1 ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact (by linarith only [h'] : 1 ≤ -((j : ℝ) - k)).trans (neg_le_abs _)
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact (by linarith only [h'] : 1 ≤ (j : ℝ) - k).trans (le_abs_self _)
  rw [he, abs_mul, abs_of_nonneg hn₀]
  exact hn.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hjk hn₀)

/-- At large degree, each off-diagonal coefficient is controlled by the corresponding
coefficient of the potential times the mode. -/
private theorem abs_inner_angularMode_cross_le (m k j : ℕ) (t : ℝ) (hk : 0 < k)
    (ht : 2 * |t| ≤ (k : ℝ)) (hne : j ≠ k) :
    |⟪angularMode m 0 j, angularMode m t k⟫_ℝ| ≤
      (|t| / ((k : ℝ) / 2)) * |⟪angularMode m 0 j, angularPotentialMul (angularMode m t k)⟫_ℝ| := by
  let E (i : ℕ) := spheroidalEigenvalue (m + i) m 0
  let L := spheroidalEigenvalue (m + k) m t
  have ht' : |L - E k| ≤ |t| := abs_spheroidalEigenvalue_sub_zero_le (Nat.le_add_right m k) t
  have htri := abs_add_le (E j - L) (L - E k)
  rw [show (E j - L) + (L - E k) = E j - E k by ring] at htri
  have hE : (k : ℝ) ≤ |E j - E k| := le_abs_spheroidalEigenvalue_zero_sub m k j hne
  have hgap : (k : ℝ) / 2 ≤ |E j - L| := by linarith only [hE, htri, ht', ht]
  have hK : 0 < (k : ℝ) / 2 := div_pos (by exact_mod_cast hk) zero_lt_two
  have he := congrArg abs (angularMode_cross_green m j k t)
  rw [abs_mul, abs_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  calc
    _ ≤ |E j - L| * |⟪angularMode m 0 j, angularMode m t k⟫_ℝ| := by
      rw [mul_comm _ ((k : ℝ) / 2)]
      exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
    _ = _ := he

/-- Choose the sign whose projection on the corresponding Legendre mode is nonnegative. -/
private def signedAngularMode (m : ℕ) (t : ℝ) (j : ℕ) : AngularL2 :=
  positiveInnerSign ⟪angularLegendreBasis m j, angularMode m t j⟫_ℝ • angularMode m t j

/-- Sign changes preserve orthonormality of the angular modes. -/
private theorem orthonormal_signedAngularMode (m : ℕ) (t : ℝ) :
    Orthonormal ℝ (signedAngularMode m t) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  dsimp only [signedAngularMode]
  rw [real_inner_smul_left, real_inner_smul_right,
    (orthonormal_iff_ite.mp (orthonormal_angularMode m t)) j k]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left (rfl : j = j)]
    let a := positiveInnerSign ⟪angularLegendreBasis m j, angularMode m t j⟫_ℝ
    rw [mul_one, ← sq, ← sq_abs a, show |a| = 1 from abs_positiveInnerSign _, one_pow]
  · simp [h]

/-- The change from the Legendre Hilbert basis to the signed modes is square-summable. -/
private theorem summable_sq_signedAngularMode_sub (m : ℕ) (t : ℝ) :
    Summable fun k : ℕ => ‖signedAngularMode m t k - angularLegendreBasis m k‖ ^ 2 := by
  let K := max 1 ⌈2 * |t|⌉₊
  let d (k : ℕ) := ‖signedAngularMode m t k - angularLegendreBasis m k‖ ^ 2
  let e (k : ℕ) := if K ≤ k then d k else 0
  let C := 8 * |t| ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hmajor : Summable fun k : ℕ => C * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C
  have hb (k : ℕ) (hk : K ≤ k) : d k ≤ C * (1 / (k : ℝ) ^ 2) := by
    have hk₁ : 0 < k := (le_max_left 1 _).trans hk
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk₁
    have ht := (Nat.le_ceil (2 * |t|)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hk))
    let v := angularMode m t k
    have hv : ‖v‖ = 1 := (orthonormal_angularMode m t).1 k
    have hw : ‖angularPotentialMul v‖ ≤ 1 := by
      exact (norm_angularPotentialMul_le v).trans_eq hv
    have hi (j : ℕ) (hne : j ≠ k) :
        |⟪angularLegendreBasis m j, v⟫_ℝ| ≤
          (|t| / ((k : ℝ) / 2)) * |⟪angularLegendreBasis m j, angularPotentialMul v⟫_ℝ| := by
      rw [angularLegendreBasis_apply]
      exact abs_inner_angularMode_cross_le m k j t hk₁ ht hne
    refine (norm_sq_positiveInnerSign_smul_sub_le (angularLegendreBasis m) k v
      (angularPotentialMul v) (|t| / ((k : ℝ) / 2)) hv hw hi).trans_eq ?_
    dsimp only [C]
    field_simp [hk₀.ne']
    ring
  have he : Summable e := hmajor.of_nonneg_of_le
    (fun k => by dsimp only [e, d]; split_ifs <;> positivity)
    (fun k => by
      by_cases hk : K ≤ k
      · simpa only [e, ite_eq_left hk] using hb k hk
      · simpa only [e, ite_eq_right hk] using
          mul_nonneg hC (by positivity : 0 ≤ 1 / (k : ℝ) ^ 2))
  have heq : e =ᶠ[cofinite] d := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop K] with k hk
    simp only [e, ite_eq_left hk]
  exact he.congr_cofinite heq

/-- The spheroidal modes are a complete orthonormal family on the angular interval. -/
private def angularHilbertBasis (m : ℕ) (t : ℝ) : HilbertBasis ℕ ℝ AngularL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_angularMode m t) (by
    obtain ⟨B, hB⟩ := exists_hilbertBasis_of_summable_sq_sub (angularLegendreBasis m)
      (orthonormal_signedAngularMode m t) (summable_sq_signedAngularMode_sub m t)
    rw [eq_bot_iff]
    intro f hf
    have hinner (j : ℕ) : ⟪angularMode m t j, f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self j)) hf
    rw [Submodule.mem_bot]
    apply B.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply, congrFun hB j, signedAngularMode,
      real_inner_smul_left, hinner, mul_zero]
    simp)

/-- The angular Hilbert basis evaluates to the chosen mode. -/
private theorem angularHilbertBasis_apply (m : ℕ) (t : ℝ) (k : ℕ) :
    angularHilbertBasis m t k = angularMode m t k := by
  simp [angularHilbertBasis]

/-- The angular approximation error is the square of the Hilbert space distance. -/
private theorem angularMode_projection_error_eq (m : ℕ) (t : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 angularMeasure) (s : Finset ℕ) :
    ‖hf.toLp f - ∑ j ∈ s, ⟪angularMode m t j, hf.toLp f⟫_ℝ • angularMode m t j‖ ^ 2 =
      ∫ x in (-1 : ℝ)..1, |f x - ∑ j ∈ s,
        spheroidalExpansionCoeff m t f (m + j) * spheroidalPs (m + j) m x t| ^ 2 := by
  let X := hf.toLp f
  let P (j : ℕ) : AngularL2 := ⟪angularMode m t j, X⟫_ℝ • angularMode m t j
  let Y := ∑ j ∈ s, P j
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_angularMeasure]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub X Y, hf.coeFn_toLp, Lp.coeFn_finsetSum s P,
    s.eventually_all.2 fun j _ => ae_angularMode_projection m j t hf] with x hsub hX hY hP
  rw [Real.inner_apply, hsub, Pi.sub_apply, hX, sq_abs, sq]
  have he : Y x = ∑ j ∈ s, spheroidalExpansionCoeff m t f (m + j) * spheroidalPs (m + j) m x t := by
    rw [show Y x = (∑ j ∈ s, (P j : ℝ → ℝ)) x from hY]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => hP j hj
  rw [he]

/-- **Mean-square expansion** (DLMF 30.4.7–30.4.9): for `f` square-integrable on `(-1, 1)`, the
partial sums `∑_{n=m}^N c_n 𝖯s^m_n(x, γ²)` with `c_n` from 30.4.8 converge to `f` in `L²(-1, 1)`.
-/
@[dlmf 30.4.E7, dlmf 30.4.E9]
theorem tendsto_spheroidalExpansion_L2 (m : ℕ) (γ2 : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Tendsto (fun N : ℕ => ∫ x in (-1 : ℝ)..1,
        |f x - (∑ n ∈ Finset.Icc m N,
          spheroidalExpansionCoeff m γ2 f n * spheroidalPs n m x γ2)| ^ 2)
      atTop (𝓝 0) := by
  let X := hf.toLp f
  let B := angularHilbertBasis m γ2
  let P (j : ℕ) : AngularL2 := ⟪angularMode m γ2 j, X⟫_ℝ • angularMode m γ2 j
  have hB (j : ℕ) : B j = angularMode m γ2 j := angularHilbertBasis_apply m γ2 j
  have hP : HasSum P X := by
    simpa only [HilbertBasis.repr_apply_apply, hB] using B.hasSum_repr X
  have hi : Tendsto (fun N : ℕ => N + 1 - m) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (K + m)] with N hN
    omega
  have hs : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1 - m), P j) atTop (𝓝 X) :=
    hP.tendsto_sum_nat.comp hi
  have hd : Tendsto (fun N : ℕ => X - ∑ j ∈ Finset.range (N + 1 - m), P j) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := X)).sub hs
  have hn := hd.norm.pow 2
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
  let e : ℕ ↪ ℕ := ⟨fun j => m + j, by intro a b h; exact Nat.add_left_cancel h⟩
  have he (N : ℕ) : Finset.Icc m N = (Finset.range (N + 1 - m)).map e := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    -- unfold the finset membership to arithmetic for `omega`
    change (m ≤ n ∧ n ≤ N) ↔ ∃ j, j < N + 1 - m ∧ m + j = n
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨n - m, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  simp_rw [he, Finset.sum_map]
  change Tendsto (fun N : ℕ => ∫ x in (-1 : ℝ)..1,
    |f x - ∑ j ∈ Finset.range (N + 1 - m),
      spheroidalExpansionCoeff m γ2 f (m + j) * spheroidalPs (m + j) m x γ2| ^ 2)
    atTop (𝓝 0)
  simp_rw [← angularMode_projection_error_eq m γ2 hf]
  exact hn

/-- The polynomial-based Ferrers functions use continuous endpoint values. -/
private lemma continuous_re_ferrersPNat (n m : ℕ) :
    Continuous (fun x : ℝ => (DLMF.Legendre.ferrersPNat n m x).re) := by
  have hi : Continuous (iteratedDeriv m (DLMF.OrthogonalPolynomials.legendrePolynomialP n)) :=
    ContDiff.continuous_iteratedDeriv' m
      (DLMF.Legendre.differentiable_legendrePolynomialP n).contDiff
  have hc : Continuous (fun x : ℝ => (Real.sqrt (1 - x ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))
  have he : Continuous (fun x : ℝ => DLMF.Legendre.ferrersPNat n m x) := by
    simp only [DLMF.Legendre.ferrersPNat_def]
    exact (continuous_const.mul (hc.pow _)).mul (hi.comp Complex.continuous_ofReal)
  exact Complex.continuous_re.comp he

/-- The uncoupled modes agree with the integer Ferrers functions on the closed interval. -/
private lemma spheroidalPs_zero_eq_ferrersPNat (m j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    spheroidalPs (m + j) m x 0 = (DLMF.Legendre.ferrersPNat (m + j) m x).re := by
  have he : EqOn (fun x => spheroidalPs (m + j) m x 0)
      (fun x => (DLMF.Legendre.ferrersPNat (m + j) m x).re) (Ioo (-1 : ℝ) 1) := by
    intro x hx
    have H := spheroidalPs_gamma_zero (Nat.le_add_right m j) hx
    rw [← DLMF.Legendre.ferrersPNat_eq (m + j) m hx] at H
    exact (congrArg Complex.re H)
  exact he.of_subset_closure (continuous_angularSpheroidalMode m j 0).continuousOn
    (continuous_re_ferrersPNat (m + j) m).continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) hx

/-- The angular Hilbert basis, its mixed Green identity and its zero-coupling normalization. -/
private def angularProjectionData (m : ℕ) : AngularProjectionData m where
  basis := angularHilbertBasis m
  basis_apply := angularHilbertBasis_apply m
  eigenvalue_zero := fun j => spheroidalEigenvalue_gamma_zero (Nat.le_add_right m j)
  cross_green := angularMode_cross_green m
  mode_zero := fun j _ hx => spheroidalPs_zero_eq_ferrersPNat m j hx

/-- **Equiconvergence** (DLMF §30.4(iv)): for `f` square-integrable on `(-1, 1)`, the difference
between the partial sums of the expansion 30.4.7 and of the Ferrers expansion
`∑_{n=m}^N d_n 𝖯^m_n(x)`, `d_n = (n+1/2) (n-m)!/(n+m)! ∫_{-1}^1 f 𝖯^m_n`, converges to `0`
uniformly for `-1 ≤ x ≤ 1`, using the polynomial-based Ferrers functions with
their continuous endpoint values. -/
@[dlmf 30.4.iv]
theorem tendstoUniformlyOn_spheroidalExpansion_sub_ferrers (m : ℕ) (γ2 : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) =>
        ∑ n ∈ Finset.Icc m N, spheroidalExpansionCoeff m γ2 f n * spheroidalPs n m x γ2 -
          ∑ n ∈ Finset.Icc m N, ((n : ℝ) + 1 / 2) * (((n - m).factorial : ℝ) / (n + m).factorial) *
            (∫ t in (-1 : ℝ)..1, f t * (Legendre.ferrersPNat n m t).re) *
            (Legendre.ferrersPNat n m x).re)
      (fun _ => 0) atTop (Icc (-1 : ℝ) 1) := by
  exact tendstoUniformlyOn_spheroidalExpansion_sub_ferrers_from_projection
    (angularProjectionData m) γ2 hf

/-! ### Functions of the second kind (§30.5) -/

end DLMF.Spheroidal
