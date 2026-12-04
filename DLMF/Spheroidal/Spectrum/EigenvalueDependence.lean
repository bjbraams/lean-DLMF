/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.Spheroidal.Spectrum.ParameterDependence
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.Spheroidal.Existence
import DLMF.Spheroidal.Parity
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMFMathlib.Order.Set.NthLeast
import TauCeti.Analysis.Analytic.Inverse
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.SpecialValueTools
import DLMF.OrthogonalPolynomials.Topics

/-!
# Parameter dependence of the spheroidal eigenvalues

The simple spectral zeros of the Frobenius midpoint data depend analytically on the
spheroidal parameter. The zero count on compact intervals preserves the index along each
local branch. At zero parameter the Frobenius solutions at the eigenvalues reduce to
normalized ultraspherical polynomials.
-/

public noncomputable section

open Complex Set Filter DLMF.Hypergeometric DLMF.OrthogonalPolynomials
open scoped Topology Real

namespace DLMF.Spheroidal

/-- The product of the values at the midpoint giving the eigenvalue condition. -/
private def spectralCharacteristic (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  frobeniusSolutionReal m p.1 p.2 0 * frobeniusSolutionRealDeriv m p.1 p.2 0

/-- The spectral characteristic function is jointly real analytic. -/
private theorem spectralCharacteristic_analyticAt (m : ℕ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (spectralCharacteristic m) p := by
  obtain ⟨hVal, hDer⟩ := analyticOnNhd_frobeniusSeries_and_deriv_joint m (u := -1) (by simp)
  let F : ℂ × ℂ → ℂ := fun z =>
    frobeniusSeries m z.1 z.2 (-1) * frobeniusSeriesDeriv m z.1 z.2 (-1)
  have hF (z : ℂ × ℂ) : AnalyticAt ℂ F z := (hVal z trivial).mul (hDer z trivial)
  have hshift : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2 - (m : ℝ) * (m + 1)) p :=
    analyticAt_snd.sub analyticAt_const
  let σ : ℝ × ℝ → ℂ × ℂ := fun z => ((z.1 : ℂ), shiftedEigenvalue m z.2)
  have hparam : AnalyticAt ℝ σ p := ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).prod
    ((Complex.ofRealCLM.analyticAt _).comp hshift)
  have hFr : AnalyticAt ℝ F (σ p) := (hF (σ p)).restrictScalars
  have hFc := hFr.comp hparam
  refine ((Complex.reCLM.analyticAt _).comp hFc).congr (Eventually.of_forall fun z => ?_)
  have hVal := frobeniusSolution_ofReal m z.1 z.2 0
  have hDer := deriv_frobeniusSolution_ofReal m z.1 z.2 (x := 0) (by norm_num)
  simp only [ofReal_zero, frobeniusSolution_def, zero_sub] at hVal
  rw [ofReal_zero, deriv_frobeniusSolution m _ _ (by norm_num : ‖(0 : ℂ) - 1‖ < 5 / 3),
    zero_sub] at hDer
  change (F ((z.1 : ℂ), shiftedEigenvalue m z.2)).re = spectralCharacteristic m z
  simp only [F, hVal, hDer, ← Complex.ofReal_mul, Complex.ofReal_re, spectralCharacteristic]

/-- **Analyticity** (DLMF §30.3(ii)): `λ^m_n(γ²)` is a real-analytic function of the real
variable `γ²`. -/
@[dlmf 30.3.ii]
theorem analyticAt_spheroidalEigenvalue {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    AnalyticAt ℝ (fun t => spheroidalEigenvalue n m t) γ2 := by
  let x₀ := spheroidalEigenvalue n m γ2
  let F := spectralCharacteristic m
  let S := factorSpectrum m
  have hspec := spheroidalEigenvalue_spec hmn γ2
  rw [spheroidalSpectrum_eq_factorSpectrum] at hspec
  have hmem (t x : ℝ) : x ∈ S t ↔ F (t, x) = 0 := mem_factorSpectrum_iff m t x
  have hA (p : ℝ × ℝ) : AnalyticAt ℝ F p := spectralCharacteristic_analyticAt m p
  have hF₀ : F (γ2, x₀) = 0 := (hmem _ _).1 hspec.1
  have hsimple (t x : ℝ) (hx : F (t, x) = 0) : deriv (fun l => F (t, l)) x ≠ 0 :=
    deriv_frobeniusReal_mul_deriv_zero_ne_zero m t x hx
  obtain ⟨g, hg, hg₀, hgroot, hgraph⟩ :=
    (hA (γ2, x₀)).exists_analyticAt_eventually_eq_zero_iff hF₀ (hsimple _ _ hF₀)
  obtain ⟨ε, hε, hgraph⟩ := Metric.eventually_nhds_iff_ball.mp hgraph
  have hgr (t x : ℝ) (ht : |t - γ2| < ε) (hx : |x - x₀| < ε) : F (t, x) = 0 ↔ g t = x :=
    hgraph (t, x) (by
      simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro ht hx)
  let d := x₀ - ε / 2
  let L := min d ((m : ℝ) * (m + 1) - (|γ2| + 1) - 1)
  have hlo (t x : ℝ) (ht : |t| < |γ2| + 1) (hx : x ≤ L) : F (t, x) ≠ 0 := by
    apply frobeniusReal_mul_deriv_zero_ne_zero m t x
    have hL : L ≤ (m : ℝ) * (m + 1) - (|γ2| + 1) - 1 := min_le_right _ _
    linarith
  have hcut (t : ℝ) (ht : |t - γ2| < ε) (ht' : |t| < |γ2| + 1) (hgt : |g t - x₀| < ε / 2) :
      {x | x ∈ Icc L d ∧ F (t, x) = 0} = S t ∩ Iio (g t) := by
    rw [abs_lt] at hgt
    ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      exact ⟨(hmem _ _).2 hx₀, hx.2.trans_lt (by dsimp [d]; linarith [hgt.1])⟩
    · rintro ⟨hxs, hxg⟩
      rw [mem_Iio] at hxg
      have hx₀ := (hmem _ _).1 hxs
      refine ⟨⟨le_of_not_gt (fun h => hlo t x ht' h.le hx₀), ?_⟩, hx₀⟩
      by_contra! hxd
      have hxε : |x - x₀| < ε := abs_lt.2 ⟨by dsimp [d] at hxd; linarith, by linarith [hgt.2]⟩
      exact (ne_of_lt hxg) ((hgr _ _ ht hxε).1 hx₀).symm
  have hcut₀ : {x | x ∈ Icc L d ∧ F (γ2, x) = 0} = S γ2 ∩ Iio x₀ := by
    have hr := hcut γ2 (by simpa) (by linarith) (by rw [hg₀]; simp [hε])
    rwa [hg₀] at hr
  have hd₀ : F (γ2, d) ≠ 0 := by
    intro h
    have hd : |d - x₀| < ε := by
      refine abs_lt.2 ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
    have he := (hgr γ2 d (by simpa) hd).1 h
    rw [hg₀] at he
    dsimp [d] at he
    linarith
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
  have hD (t x : ℝ) : HasDerivAt (fun l => F (t, l)) (D (t, x)) x := by
    have hl : HasDerivAt (fun l : ℝ => (t, l)) (0, 1) x := by
      simpa using (hasFDerivAt_prodMk_right t x).hasDerivAt
    exact (hA (t, x)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hl
  have hDc : Continuous D := by
    have hFD : Continuous (fderiv ℝ F) := continuous_iff_continuousAt.2
      (fun p => (hA p).fderiv.continuousAt)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp hFD
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun p => (hA p).continuousAt
  have hstable := ODE.SturmDeformation.eventually_ncard_eq
    (Y := fun t x => F (t, x)) (Y' := fun t x => D (t, x))
    (Λ := (univ : Set ℝ)) (U := (univ : Set ℝ)) isOpen_univ isOpen_univ (subset_univ (Icc L d))
    (by simpa [Function.uncurry_def] using hFc.continuousOn (s := (univ : Set (ℝ × ℝ))))
    (by simpa [Function.uncurry_def] using hDc.continuousOn (s := (univ : Set (ℝ × ℝ))))
    (fun t _ x _ => hD t x) (fun t _ x _ hx => (hD t x).deriv ▸ hsimple t x hx)
    (mem_univ γ2) (hlo γ2 L (by linarith) le_rfl) hd₀
  have hnear : ∀ᶠ t : ℝ in 𝓝 γ2, |t - γ2| < ε := by
    filter_upwards [Metric.ball_mem_nhds γ2 hε] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have hbound : ∀ᶠ t : ℝ in 𝓝 γ2, |t| < |γ2| + 1 :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (by linarith))
  have hgon : ∀ᶠ t : ℝ in 𝓝 γ2, |g t - x₀| < ε / 2 := by
    have h := hg.continuousAt.eventually (Metric.ball_mem_nhds (g γ2) (by linarith : 0 < ε / 2))
    simpa only [Metric.mem_ball, Real.dist_eq, hg₀] using h
  apply hg.congr
  filter_upwards [hstable, hnear, hbound, hgon, hgroot] with t ht htε htb htg hroot
  have hgn : g t ∈ S t := (hmem _ _).2 hroot
  have ht' := congrArg (fun k : ℕ => (k : ℕ∞)) ht
  rw [hcut t htε htb htg, hcut₀, (factorSpectrum_inter_Iio_finite m t (g t)).cast_ncard_eq,
    (factorSpectrum_inter_Iio_finite m γ2 x₀).cast_ncard_eq, hspec.2] at ht'
  have hs := spheroidalEigenvalue_spec hmn t
  rw [spheroidalSpectrum_eq_factorSpectrum] at hs
  exact Set.eq_of_encard_inter_Iio_eq hgn hs.1 ht' hs.2

/-- The parameter-zero Frobenius solution is the ultraspherical polynomial normalized at one. -/
theorem frobeniusSolution_zero_eq_normalized_ultraspherical (m k : ℕ) (z : ℂ) :
    frobeniusSolution m 0 (k * ((k : ℂ) + 2 * m + 1)) z =
      ultrasphericalPolynomial ((m : ℂ) + 1 / 2) k z /
        ultrasphericalPolynomial ((m : ℂ) + 1 / 2) k 1 := by
  let a := -(k : ℂ)
  let b := (k : ℂ) + 2 * m + 1
  let c := (m : ℂ) + 1
  let e := (k : ℂ) * b
  let d := gaussHypergeometricCoeff a b c
  have hc (j : ℕ) : c ≠ -(j : ℂ) := by
    intro he
    have hr := congrArg Complex.re he
    simp [c] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]
  have hCoeff (j : ℕ) : frobeniusCoeff m 0 e j = d j * (-1 / 2 : ℂ) ^ j := by
    induction j with
    | zero =>
      simp [d, gaussHypergeometricCoeff, pochhammer_zero, frobeniusCoeff, frobeniusShiftedCoeff]
    | succ j ih =>
      have hrec : frobeniusCoeff m 0 e (j + 1) =
          ((e - (j : ℂ) * (j + 2 * m + 1)) * frobeniusCoeff m 0 e j) /
            (2 * ((j : ℂ) + 1) * (j + m + 1)) := by
        simp [frobeniusCoeff, frobeniusShiftedCoeff]
      have hgauss : ((j : ℂ) + 1) * (c + j) * d (j + 1) = (a + j) * (b + j) * d j :=
        gaussHypergeometricCoeff_recurrence hc j
      rw [hrec, ih, pow_succ]
      have hn : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have hm : (j : ℂ) + m + 1 ≠ 0 := by exact_mod_cast (show j + m + 1 ≠ 0 by omega)
      apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hn) hm)).2
      dsimp only [c, a, b] at hgauss
      dsimp only [e, b]
      linear_combination ((-1 / 2 : ℂ) ^ j) * hgauss
  have hlam : 0 < (((m : ℂ) + 1 / 2) : ℂ).re := by simp; positivity
  rw [ultrasphericalPolynomial_div_at_one hlam, frobeniusSolution_def, frobeniusSeries_def]
  rw [show (k : ℂ) + 2 * ((m : ℂ) + 1 / 2) = b by dsimp [b]; ring,
    show (m : ℂ) + 1 / 2 + 1 / 2 = c by dsimp [c]; ring,
    SpecialValues.ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro j
  change frobeniusCoeff m 0 e j * (z - 1) ^ j = d j * ((1 - z) / 2) ^ j
  rw [hCoeff, mul_assoc, ← mul_pow]
  congr 2
  ring

end DLMF.Spheroidal
