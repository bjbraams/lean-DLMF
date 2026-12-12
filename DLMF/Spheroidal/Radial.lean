/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import DLMF.Core.Basic
import DLMF.Bessel.SphericalSeriesTools
import DLMF.Spheroidal.Basic.Equation
import DLMF.Spheroidal.CutPlaneSolutions
import Mathlib.Analysis.Calculus.Deriv.ZPow
import all DLMF.Spheroidal.Radial.Hankel
import all DLMF.Spheroidal.Radial.SeriesEstimates
import all DLMF.Spheroidal.Radial.Equation
import all DLMF.Spheroidal.Radial.HankelAmplitude
import all DLMF.Spheroidal.Radial.Fourier
import DLMF.Spheroidal.FerrersSeries.RatiosAndSecondKind
import all DLMF.Spheroidal.FerrersSeries.RecurrencesAndConvergence
import DLMF.Spheroidal.FerrersSeries.Recurrences
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Theorems
import DLMF.Spheroidal.FerrersTools
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Radial spheroidal wave functions (DLMF §30.11)

This file proves the properties of the radial spheroidal functions `S^{m(j)}_n(z, γ)`: the
functions `ψ^{(j)}_k`, convergence of the series 30.11.3 and the equation they satisfy, the
connection formulas, the asymptotic behavior, the Wronskian, the connection with `𝑃s`, `𝑄s` and
the integral representation. The first-kind integral follows from Jacobi's Rodrigues formula and
Poisson's integral for `J`, using TauCeti's `analyticAt_integral_smul` to continue the latter to
complex arguments.

## Main results

* `spheroidalPsi_one_eq`, `spheroidalPsi_three_four`: `ψ^{(1)}_k = j_k` off the cut and
  `ψ^{(3),(4)}_k = ψ^{(1)}_k ± iψ^{(2)}_k` (DLMF 30.11.1–30.11.2).
* `summable_spheroidalRadial_series`, `isSpheroidalSolutionOn_spheroidalRadial`: convergence of
  the series 30.11.3 and the radial functions as solutions of 30.2.1.
* `spheroidalRadial_three_four`: the connection formulas DLMF 30.11.5.
* `spheroidalRadial_isBigO_one_two`, `spheroidalRadial_isBigO_three_four`: the asymptotic
  behavior DLMF 30.11.6 (corrected for `j = 1, 2`).
* `wronskian_spheroidalRadial`: the Wronskian DLMF 30.11.7.
* `spheroidalRadial_one_eq`, `spheroidalRadial_two_eq`: the connection with `𝑃s`, `𝑄s`
  (DLMF 30.11.8–30.11.11).
* `spheroidalRadial_one_integral`: the integral representation DLMF 30.11.12.

## Implementation notes

The radial functions take complex `z`, `γ` with `γ²` real; statements assume `(γ^2).im = 0`.

For `j = 1, 2` DLMF 30.11.6 prints the error term `O(z⁻² e^{|ℑz|})`. The correct term is
`O(z⁻² e^{|ℑ(γz)|})` (the two agree for `γ = 1`; DLMF's form is too strong for `γ > 1`):
numerically, for `n = m = 0`, `γ = 2`, `z = iy`, the quantity
`|S^{0(1)}_0(iy, 2) - ψ^{(1)}_0(2iy)| y² e^{-y}` is `3.9·10³, 8.7·10⁷, 4.2·10¹⁶` at
`y = 10, 20, 40`, while `|S - ψ| y² e^{-2y} → 0.179`. The corrected form is stated for real
`γ > 0` (the sector condition `|ph z| ≤ π - δ` refers to real `γ`).
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Spheroidal

/-! ### §30.11(i) Definitions -/

/-- **`ψ^{(1)}_k` by the principal-branch formula** (DLMF 30.11.1, 10.47.3): for `z` off
`(-∞, 0]`, `j_k(z) = (π/(2z))^{1/2} J_{k+1/2}(z)`. -/
@[dlmf 30.11.E1]
theorem spheroidalPsi_one_eq (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    spheroidalPsi 1 k z = ((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((k : ℂ) + 1 / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set w : ℂ := z / 2
  have hw : w ∈ slitPlane := by
    have : w = ((1 / 2 : ℝ) : ℂ) * z := by simp [w]; ring
    rw [this, mem_slitPlane_iff] at *
    rcases hz with h | h
    · left; simp; linarith
    · right; simpa using h
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hwarg : w.arg ≠ π := by
    intro h; exact (mem_slitPlane_iff_arg.mp hw).1 h
  have hr : (0 : ℝ) < π / 4 := by positivity
  have e1 : (π : ℂ) / (2 * z) = ((π / 4 : ℝ) : ℂ) * w⁻¹ := by
    simp only [w]; push_cast; field_simp; ring
  have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw0
  have hp : ((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * w ^ ((1 / 2 : ℂ)) = (Real.sqrt π / 2 : ℝ) := by
    rw [e1, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hwi),
      Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add,
      Complex.log_ofReal_mul hr hwi, Complex.log_inv w hwarg]
    rw [show ((Real.log (π / 4) : ℂ) + -Complex.log w) * (1 / 2) + Complex.log w * (1 / 2) =
      ((Real.log (π / 4) / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, show π / 4 = (π ^ (1 / 2 : ℝ) / 2) ^ (2 : ℝ) by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by positivity)]
      norm_num]
    rw [Real.log_rpow (by positivity), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_log (by positivity)]
  simp only [spheroidalPsi, ↓reduceIte, DLMF.Bessel.sphericalJ]
  rw [DLMF.Bessel.besselJ_eq_regularized,
    Complex.cpow_add _ _ (by simpa [w] using hw0), Complex.cpow_natCast]
  rw [show (k : ℂ) + 1 / 2 + 1 = (k : ℂ) + 3 / 2 by ring]
  have : z / 2 = w := rfl
  rw [this]
  calc _ = (((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * w ^ ((1 / 2 : ℂ))) * w ^ k *
        regularizedHGFun ∅ {(k : ℂ) + 3 / 2} (-(z ^ 2 / 4)) := by
          rw [hp]; simp only [w]; push_cast; rw [div_pow]; field_simp; ring_nf
    _ = _ := by ring

/-- `ψ^{(3)}_k = ψ^{(1)}_k + iψ^{(2)}_k` and `ψ^{(4)}_k = ψ^{(1)}_k - iψ^{(2)}_k` off `(-∞, 0]`
(DLMF 30.11.1–30.11.2 with `H^{(1),(2)}_ν = J_ν ± iY_ν`). Proved from `spheroidalPsi_one_eq`. -/
@[dlmf 30.11.E2]
theorem spheroidalPsi_three_four (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    spheroidalPsi 3 k z = spheroidalPsi 1 k z + I * spheroidalPsi 2 k z ∧
      spheroidalPsi 4 k z = spheroidalPsi 1 k z - I * spheroidalPsi 2 k z := by
  rw [spheroidalPsi_one_eq k hz]
  simp only [spheroidalPsi, spheroidalCylinder]
  norm_num
  constructor <;> ring

/-! ### Convergence of the series 30.11.3 -/

/-- **Convergence of the series 30.11.3**: for `γ ≠ 0` with `γ²` real, the series
`∑_{2k ≥ m-n} a^{-m}_{n,k}(γ²) ψ^{(j)}_{n+2k}(γz)` converges for `z ≠ 0` (`j = 1`) and for
`|z| > 1` (`j = 2, 3, 4`). Proved by the ratio test on a majorant: `k² a_k/a_{k-1} → γ²/16`
(30.8.7), the bound of `j_N` by its series, and for `j = 2, 3, 4` the three-term recurrence of
`ψ^{(j)}_N`, which gives `|ψ^{(j)}_N(w)| ≤ C ∏_{i<N} ((2i+1)/|w| + 1)`; the ratio of the majorant
tends to `0` (`j = 1`) or `1/|z|²` (`j = 2, 3, 4`). -/
@[dlmf 30.11.E3]
theorem summable_spheroidalRadial_series {j n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (hγ2 : (γ ^ 2).im = 0) (hj : j ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hz : if j = 1 then z ≠ 0 else 1 < ‖z‖) :
    Summable (fun k : ℤ => (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
      spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z)) := by
  set γ2 := (γ ^ 2).re with hγ2def
  have hγ2c : (γ2 : ℂ) = γ ^ 2 := Complex.ext (by simp [γ2]) (by simp [hγ2])
  have hγ2n : |γ2| = ‖γ‖ ^ 2 := by
    rw [← norm_pow, ← hγ2c, Complex.norm_real, Real.norm_eq_abs]
  have hγ20 : γ2 ≠ 0 := by
    intro h; rw [h] at hγ2n; simp at hγ2n; exact hγ (by simpa using hγ2n.symm)
  have hz0 : z ≠ 0 := by
    split_ifs at hz with h
    · exact hz
    · intro h0; rw [h0, norm_zero] at hz; linarith
  set w := γ * z with hwdef
  have hw : w ≠ 0 := mul_ne_zero hγ hz0
  set r := ‖w‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hw
  refine Summable.of_nat_of_neg ?_ ?_
  swap
  · refine summable_of_ne_finset_zero (s := Finset.range ((n - m) / 2 + 1)) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    have : spheroidalCoeffNeg n m γ2 (-(k : ℤ)) = 0 := by
      have hlt : ¬(-(((n - m) / 2 : ℕ) : ℤ) ≤ -(k : ℤ)) := by omega
      unfold spheroidalCoeffNeg; simp only [hlt, ↓reduceIte]
    simp [this]
  -- the majorant
  obtain ⟨B, hB, hBle, L, hL, hl⟩ : ∃ B : ℕ → ℝ, (∀ N, 0 < B N) ∧
      (∀ N, ‖spheroidalPsi j N w‖ ≤ B N) ∧ ∃ L : ℝ,
      Tendsto (fun k : ℕ => B (n + 2 * (k + 1)) / B (n + 2 * k) / ((k : ℝ) + 1) ^ 2) atTop
        (𝓝 L) ∧ |γ2| / 16 * L < 1 := by
    by_cases hj1 : j = 1
    · subst hj1
      set B : ℕ → ℝ := fun N => Real.sqrt π * r ^ N / 2 ^ (N + 1) *
        (Real.exp (r ^ 2 / 4) / Real.Gamma (N + 3 / 2)) with hBdef
      have hBpos : ∀ N, 0 < B N := fun N => by
        have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < N + 3 / 2)
        have := Real.sqrt_pos.2 Real.pi_pos
        positivity
      refine ⟨B, hBpos, fun N => ?_, 0, ?_, by simp⟩
      · simpa [spheroidalPsi] using DLMF.Bessel.SphericalSeries.norm_sphericalJ_le N w
      have key : ∀ k : ℕ, B (n + 2 * (k + 1)) / B (n + 2 * k) / ((k : ℝ) + 1) ^ 2 =
          r ^ 2 / 4 * (1 / ((k : ℝ) + 1)) ^ 4 /
            ((((n : ℝ) - 1 / 2) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) + 1 / 2) + 2 * ((k : ℝ) + 1)) /
              ((k : ℝ) + 1) ^ 2) := by
        intro k
        have hN : (0 : ℝ) < (n + 2 * k : ℕ) + 3 / 2 := by positivity
        have hg : Real.Gamma (((n + 2 * (k + 1) : ℕ) : ℝ) + 3 / 2) =
            ((((n + 2 * k : ℕ) : ℝ) + 3 / 2) + 1) * (((n + 2 * k : ℕ) : ℝ) + 3 / 2) *
              Real.Gamma (((n + 2 * k : ℕ) : ℝ) + 3 / 2) := by
          rw [show ((n + 2 * (k + 1) : ℕ) : ℝ) + 3 / 2 =
              ((((n + 2 * k : ℕ) : ℝ) + 3 / 2) + 1) + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
          ring
        have hG0 := (Real.Gamma_pos_of_pos hN).ne'
        have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
        have he := (Real.exp_pos (r ^ 2 / 4)).ne'
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        set P : ℝ := ((n + 2 * k : ℕ) : ℝ) + 3 / 2 with hP
        have hP0 : P ≠ 0 := hN.ne'
        have hP1 : P + 1 ≠ 0 := by positivity
        have hr0 := hr.ne'
        have s1 : B (n + 2 * (k + 1)) / B (n + 2 * k) = r ^ 2 / (4 * ((P + 1) * P)) := by
          simp only [hBdef]
          rw [hg, ← hP]
          rw [show n + 2 * (k + 1) = (n + 2 * k) + 2 by ring, pow_add, pow_add,
            show n + 2 * k + 2 + 1 = (n + 2 * k + 1) + 2 by ring, pow_add]
          field_simp
          ring
        have e1 : ((n : ℝ) - 1 / 2) + 2 * ((k : ℝ) + 1) = P := by rw [hP]; push_cast; ring
        have e2 : ((n : ℝ) + 1 / 2) + 2 * ((k : ℝ) + 1) = P + 1 := by rw [hP]; push_cast; ring
        rw [s1, e1, e2]
        field_simp
      have h0 : Tendsto (fun k : ℕ => r ^ 2 / 4 * (1 / ((k : ℝ) + 1)) ^ 4 /
          ((((n : ℝ) - 1 / 2) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) + 1 / 2) + 2 * ((k : ℝ) + 1)) /
            ((k : ℝ) + 1) ^ 2)) atTop (𝓝 (r ^ 2 / 4 * 0 ^ 4 / 4)) :=
        ((tendsto_inv_succ.pow 4).const_mul (r ^ 2 / 4)).div
          (tendsto_quad_div ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) (by norm_num)
      rw [show r ^ 2 / 4 * (0 : ℝ) ^ 4 / 4 = 0 by ring] at h0
      exact h0.congr fun k => (key k).symm
    · have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
      have hz1 : 1 < ‖z‖ := by simpa [hj1] using hz
      set f : ℕ → ℂ := fun N => spheroidalPsi j N w with hf
      set C := max ‖f 0‖ ‖f 1‖
      have hC : 0 ≤ C := le_max_of_le_left (norm_nonneg _)
      set B : ℕ → ℝ := fun N => (C + 1) * ∏ i ∈ Finset.range N, ((2 * i + 1) / r + 1) with hBdef
      have hfac : ∀ i : ℕ, 0 < (2 * (i : ℝ) + 1) / r + 1 := fun i => by positivity
      have hBpos : ∀ N, 0 < B N := fun N =>
        mul_pos (by linarith) (Finset.prod_pos fun i _ => hfac i)
      refine ⟨B, hBpos, fun N => ?_, 16 / r ^ 2, ?_, ?_⟩
      · refine (norm_le_of_recurrence hw (fun N => spheroidalPsi_recurrence hj' N hw) N).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith)
          (Finset.prod_nonneg fun i _ => (hfac i).le)
      · have key : ∀ k : ℕ, B (n + 2 * (k + 1)) / B (n + 2 * k) / ((k : ℝ) + 1) ^ 2 =
            4 / r ^ 2 * ((((2 * n - 3 + r) / 2) + 2 * ((k : ℝ) + 1)) *
              (((2 * n - 1 + r) / 2) + 2 * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2) := by
          intro k
          have hP := (Finset.prod_pos (s := Finset.range (n + 2 * k)) fun i _ => hfac i).ne'
          simp only [hBdef]
          rw [show n + 2 * (k + 1) = (n + 2 * k + 1) + 1 by ring, Finset.prod_range_succ,
            Finset.prod_range_succ]
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          have hC1 : C + 1 ≠ 0 := by linarith
          have hr0 := hr.ne'
          field_simp
          push_cast
          ring
        have := (tendsto_quad_div ((2 * n - 3 + r) / 2) ((2 * n - 1 + r) / 2)).const_mul
          (4 / r ^ 2)
        rw [show 4 / r ^ 2 * 4 = 16 / r ^ 2 by ring] at this
        exact this.congr fun k => (key k).symm
      · have hrz : r = ‖γ‖ * ‖z‖ := by rw [hrdef, hwdef, norm_mul]
        have hγ0 : 0 < ‖γ‖ := norm_pos_iff.2 hγ
        rw [hγ2n, hrz]
        have : ‖γ‖ ^ 2 / 16 * (16 / (‖γ‖ * ‖z‖) ^ 2) = 1 / ‖z‖ ^ 2 := by
          field_simp
        rw [this, div_lt_one (by positivity)]
        nlinarith
  have hsum := summable_abs_spheroidalCoeffNeg_mul hmn hγ20 hB hL hl
  refine Summable.of_norm_bounded hsum fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ((n : ℤ) + 2 * (k : ℤ)).toNat = n + 2 * k by omega]
  exact mul_le_mul_of_nonneg_left (hBle _) (abs_nonneg _)

/-- **Connection formulas** (DLMF 30.11.5): `S^{m(3)}_n = S^{m(1)}_n + iS^{m(2)}_n` and
`S^{m(4)}_n = S^{m(1)}_n - iS^{m(2)}_n` for `|z| > 1`, `γz` off `(-∞, 0]`. Proved from the
convergence of 30.11.3 and `spheroidalPsi_three_four`. -/
@[dlmf 30.11.E5]
theorem spheroidalRadial_three_four {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (hγ2 : (γ ^ 2).im = 0) (hz : 1 < ‖z‖) (hγz : γ * z ∈ slitPlane) :
    spheroidalRadial 3 n m z γ = spheroidalRadial 1 n m z γ + I * spheroidalRadial 2 n m z γ ∧
      spheroidalRadial 4 n m z γ = spheroidalRadial 1 n m z γ - I * spheroidalRadial 2 n m z γ := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 := summable_spheroidalRadial_series (j := 1) hmn hγ hγ2 (by simp) (by simpa using hz0)
  have h2 := summable_spheroidalRadial_series (j := 2) hmn hγ hγ2 (by simp) (by simpa using hz)
  have h2' := h2.mul_left I
  have key : ∀ k : ℤ, (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
      spheroidalPsi 3 ((n : ℤ) + 2 * k).toNat (γ * z) =
        (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
          spheroidalPsi 1 ((n : ℤ) + 2 * k).toNat (γ * z) +
        I * ((spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
          spheroidalPsi 2 ((n : ℤ) + 2 * k).toNat (γ * z)) := by
    intro k; rw [(spheroidalPsi_three_four _ hγz).1]; ring
  have key' : ∀ k : ℤ, (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
      spheroidalPsi 4 ((n : ℤ) + 2 * k).toNat (γ * z) =
        (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
          spheroidalPsi 1 ((n : ℤ) + 2 * k).toNat (γ * z) -
        I * ((spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
          spheroidalPsi 2 ((n : ℤ) + 2 * k).toNat (γ * z)) := by
    intro k; rw [(spheroidalPsi_three_four _ hγz).2]; ring
  constructor
  · simp only [spheroidalRadial]
    rw [tsum_congr key, h1.tsum_add h2', tsum_mul_left]
    ring
  · simp only [spheroidalRadial]
    rw [tsum_congr key', h1.tsum_sub h2', tsum_mul_left]
    ring

/-! ### §30.11(iii) Asymptotic behaviour -/

/-- Summability of the Hankel error majorant with radial coefficients. -/
private lemma summable_hankelPolynomialErrorMajorant {n m : ℕ} (hmn : m ≤ n) {γ : ℝ}
    (hγ : 0 < γ) :
    let R := (2 * γ)⁻¹
    Summable fun k : ℤ => |spheroidalCoeffNeg n m (γ ^ 2) k| *
      ((((n : ℤ) + 2 * k).toNat + 1 : ℝ) ^ 2 *
        hankelPolynomialMajorant R ((n : ℤ) + 2 * k).toNat) := by
  let R := (2 * γ)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  let M : ℕ → ℝ := fun N => (N + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R N
  have hM : ∀ N, 0 < M N := fun N => by
    dsimp [M]
    exact mul_pos (by positivity) (hankelPolynomialMajorant_pos hR.le N)
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero _ hγ.ne'
  have hsmall : |γ ^ 2| / 16 * (16 * R ^ 2) < 1 := by
    rw [abs_of_nonneg (sq_nonneg γ)]
    dsimp [R]
    field_simp
    nlinarith [sq_pos_of_pos hγ]
  have hs := summable_abs_spheroidalCoeffNeg_mul hmn hγ2 hM
    (tendsto_hankelPolynomialErrorMajorant_ratio n hR) hsmall
  change Summable fun k : ℤ => |spheroidalCoeffNeg n m (γ ^ 2) k| * M ((n : ℤ) + 2 * k).toNat
  refine Summable.of_nat_of_neg ?_ ?_
  · convert hs using 1
    funext k
    rw [show ((n : ℤ) + 2 * (k : ℤ)).toNat = n + 2 * k by omega]
  · refine summable_of_ne_finset_zero (s := Finset.range ((n - m) / 2 + 1)) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hlt : ¬(-(((n - m) / 2 : ℕ) : ℤ) ≤ -(k : ℤ)) := by omega
    simp only [spheroidalCoeffNeg_def, hlt, ↓reduceIte, abs_zero, zero_mul]


/-- Coefficient bound for the reciprocal-argument Hankel error. -/
private def radialHankelErrorMajorant (n m : ℕ) (γ : ℝ) (k : ℤ) : ℝ :=
  let ν := ((n : ℤ) + 2 * k).toNat
  |spheroidalCoeffNeg n m (γ ^ 2) k| * ((ν + 1 : ℝ) ^ 2 *
    hankelPolynomialMajorant (2 * γ)⁻¹ ν)

/-- Majorize a radial Hankel error term. -/
private lemma norm_radialHankelErrorTerm_le {n m : ℕ} {γ : ℝ} {s u : ℂ}
    (hs : ‖s‖ = 1) (hu : ‖u‖ ≤ (2 * γ)⁻¹) (k : ℤ) :
    ‖radialHankelErrorTerm n m (γ ^ 2) s u k‖ ≤ radialHankelErrorMajorant n m γ k * ‖u‖ := by
  simp only [radialHankelErrorTerm, radialHankelErrorMajorant, norm_mul, norm_zpow, norm_neg,
    norm_one, one_zpow, mul_one, norm_real, Real.norm_eq_abs]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_hankelPolynomial_sub_one_le hs hu _).2 (abs_nonneg _)

/-- Absolute summability of the radial Hankel errors. -/
private lemma summable_norm_radialHankelErrorTerm {n m : ℕ} (hmn : m ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {s u : ℂ} (hs : ‖s‖ = 1) (hu : ‖u‖ ≤ (2 * γ)⁻¹) :
    Summable fun k : ℤ => ‖radialHankelErrorTerm n m (γ ^ 2) s u k‖ := by
  have h : Summable (radialHankelErrorMajorant n m γ) :=
    summable_hankelPolynomialErrorMajorant hmn hγ
  refine Summable.of_norm_bounded (h.mul_right ‖u‖) fun k => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_radialHankelErrorTerm_le hs hu k

/-- Bound the sum of the radial Hankel errors. -/
private lemma norm_tsum_radialHankelErrorTerm_le {n m : ℕ} (hmn : m ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {s u : ℂ} (hs : ‖s‖ = 1) (hu : ‖u‖ ≤ (2 * γ)⁻¹) :
    ‖∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2) s u k‖ ≤
      (∑' k : ℤ, radialHankelErrorMajorant n m γ k) * ‖u‖ := by
  have hsum : Summable (radialHankelErrorMajorant n m γ) :=
    summable_hankelPolynomialErrorMajorant hmn hγ
  have hnorm := summable_norm_radialHankelErrorTerm hmn hγ hs hu
  refine norm_tsum_le_tsum_norm hnorm |>.trans ?_
  rw [← tsum_mul_right]
  exact hnorm.tsum_le_tsum (norm_radialHankelErrorTerm_le hs hu) (hsum.mul_right _)

/-- Represent the radial functions of kinds three and four by Hankel waves. -/
private lemma spheroidalRadial_hankel_eq {j n m : ℕ} (hj : j = 3 ∨ j = 4) (hmn : m ≤ n)
    {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : 2 ≤ ‖z‖) (hslit : (γ : ℂ) * z ∈ slitPlane) :
    let s : ℂ := if j = 3 then I else -I
    let w : ℂ := γ * z
    let A : ℂ := spheroidalANeg n m (γ ^ 2)
    spheroidalRadial j n m z γ = radialHankelLeading n s w *
      ((1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) / A) *
      (A + ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2) s w⁻¹ k) := by
  have hγ0 : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have hγ2 : ((γ : ℂ) ^ 2).im = 0 := by rw [← ofReal_pow, ofReal_im]
  simpa only [← ofReal_pow, ofReal_re] using
    spheroidalRadial_hankel_eq_complex hj hmn hγ0 hγ2 hz hslit

/-- The norm tends to infinity along the sector filter. -/
private lemma tendsto_norm_sector (α : ℝ) :
    Tendsto (fun z : ℂ => ‖z‖) (DLMF.Core.sector α) atTop := by
  rw [DLMF.Core.sector_def]
  exact tendsto_comap.mono_left inf_le_left

/-- Reciprocals tend to zero along the sector filter. -/
private lemma tendsto_inv_sector (α : ℝ) :
    Tendsto (fun z : ℂ => z⁻¹) (DLMF.Core.sector α) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_norm_sector α).inv_tendsto_atTop.congr fun z => ?_
  exact (norm_inv z).symm

/-- Eventual admissibility of scaled sector arguments on the slit plane. -/
private lemma eventually_mul_mem_slitPlane_sector {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ z : ℂ in DLMF.Core.sector (π - δ), (γ : ℂ) * z ∈ slitPlane := by
  have hmem : ∀ᶠ z : ℂ in DLMF.Core.sector (π - δ), z ≠ 0 ∧ |arg z| ≤ π - δ :=
    (show ∀ᶠ z : ℂ in 𝓟 {z : ℂ | z ≠ 0 ∧ |arg z| ≤ π - δ}, z ≠ 0 ∧ |arg z| ≤ π - δ from
      eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  filter_upwards [hmem] with z hz
  refine mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero (ofReal_ne_zero.mpr hγ.ne') hz.1⟩
  rw [arg_real_mul z hγ]
  exact ne_of_lt ((le_abs_self _).trans_lt (hz.2.trans_lt (by linarith)))

/-- Norm of the reciprocal of a real multiple. -/
private lemma norm_inv_real_mul {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    ‖((γ : ℂ) * z)⁻¹‖ = γ⁻¹ * ‖z⁻¹‖ := by
  rw [norm_inv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hγ, mul_inv, norm_inv]

/-- Eventual sector bound for the reciprocal of a real multiple. -/
private lemma eventually_norm_inv_real_mul_le {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    ∀ᶠ z : ℂ in DLMF.Core.sector α, ‖((γ : ℂ) * z)⁻¹‖ ≤ (2 * γ)⁻¹ := by
  filter_upwards [(tendsto_norm_sector α).eventually_ge_atTop (2 : ℝ)] with z hz
  rw [norm_inv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hγ]
  exact inv_anti₀ (by positivity) (by nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hz)])

/-- Estimate the deviation of the radial prefactor from one at infinity. -/
private lemma spheroidalRadialPrefactor_sub_one_isBigO (m : ℕ) (α : ℝ) :
    (fun z : ℂ => (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) - 1) =O[DLMF.Core.sector α]
      (fun z : ℂ => z⁻¹) := by
  have hbase := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))
  have hd := hbase.cpow_const (c := (m : ℂ) / 2) (by simp : (1 - (0 : ℂ)) ∈ slitPlane)
  have hpow : Tendsto (fun z : ℂ => (z⁻¹) ^ 2) (DLMF.Core.sector α) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (tendsto_inv_sector α).pow 2
  have happrox := hd.isBigO_sub.comp_tendsto hpow
  have happrox' : (fun z : ℂ => (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) - 1) =O[DLMF.Core.sector α]
      (fun z : ℂ => (z⁻¹) ^ 2) := by
    simpa [Function.comp_def, zpow_neg, inv_pow, zpow_ofNat] using happrox
  refine happrox'.trans (IsBigO.of_bound 1 ?_)
  have hn : Tendsto (fun z : ℂ => ‖z⁻¹‖) (DLMF.Core.sector α) (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_inv_sector α).norm
  filter_upwards [hn.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with z hz
  rw [norm_pow, one_mul, pow_two]
  exact mul_le_of_le_one_right (norm_nonneg _) hz

/-- Asymptotic bound for the summed Hankel correction. -/
private lemma radialHankelErrorSum_isBigO {n m : ℕ} (hmn : m ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {s : ℂ} (hs : ‖s‖ = 1) (α : ℝ) :
    (fun z : ℂ => ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2) s ((γ : ℂ) * z)⁻¹ k)
      =O[DLMF.Core.sector α] (fun z : ℂ => z⁻¹) := by
  let C := ∑' k : ℤ, radialHankelErrorMajorant n m γ k
  refine IsBigO.of_bound (C * γ⁻¹) ?_
  filter_upwards [eventually_norm_inv_real_mul_le hγ α] with z hz
  simpa only [norm_inv_real_mul hγ, ← mul_assoc, C] using
    norm_tsum_radialHankelErrorTerm_le hmn hγ hs hz

/-- Bound the Hankel polynomial minus one at a reciprocal scaled argument. -/
private lemma hankelPolynomial_inv_real_mul_sub_one_isBigO (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {s : ℂ} (hs : ‖s‖ = 1) (α : ℝ) :
    (fun z : ℂ => hankelPolynomial s n ((γ : ℂ) * z)⁻¹ - 1) =O[DLMF.Core.sector α]
      (fun z : ℂ => z⁻¹) := by
  let C := (n + 1 : ℝ) ^ 2 * hankelPolynomialMajorant (2 * γ)⁻¹ n
  refine IsBigO.of_bound (C * γ⁻¹) ?_
  filter_upwards [eventually_norm_inv_real_mul_le hγ α] with z hz
  simpa only [norm_inv_real_mul hγ, ← mul_assoc, C] using
    (norm_hankelPolynomial_sub_one_le hs hz n).2


/-- Sector error bound for the radial Hankel approximation. -/
private lemma spheroidalRadial_hankel_sub_isBigO {j n m : ℕ} (hj : j = 3 ∨ j = 4) (hmn : m ≤ n)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    let s : ℂ := if j = 3 then I else -I
    (fun z : ℂ => spheroidalRadial j n m z γ - spheroidalPsi j n (γ * z))
      =O[DLMF.Core.sector (π - δ)] (fun z : ℂ => radialHankelLeading n s (γ * z) * z⁻¹) := by
  let α := π - δ
  let l := DLMF.Core.sector α
  let s : ℂ := if j = 3 then I else -I
  let A : ℂ := spheroidalANeg n m (γ ^ 2)
  let p : ℂ → ℂ := fun z => (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)
  let E : ℂ → ℂ := fun z => ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2) s ((γ : ℂ) * z)⁻¹ k
  let P : ℂ → ℂ := fun z => hankelPolynomial s n ((γ : ℂ) * z)⁻¹
  let L : ℂ → ℂ := fun z => radialHankelLeading n s (γ * z)
  have hs : ‖s‖ = 1 := by rcases hj with rfl | rfl <;> simp [s]
  have hA : A ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn (γ ^ 2))
  have hp := spheroidalRadialPrefactor_sub_one_isBigO m α
  have hE := radialHankelErrorSum_isBigO hmn hγ hs α
  have hP := hankelPolynomial_inv_real_mul_sub_one_isBigO n hγ hs α
  have hpT : Tendsto p l (𝓝 1) := by
    simpa [p, l] using (hp.trans_tendsto (tendsto_inv_sector α)).add_const (1 : ℂ)
  have hpA := (hpT.div_const A).isBigO_one ℂ
  have hprod : (fun z => p z / A * E z) =O[l] fun z : ℂ => z⁻¹ := by
    simpa only [one_mul] using hpA.mul hE
  have hsub : (fun z => p z / A * (A + E z) - P z) =O[l] fun z : ℂ => z⁻¹ := by
    refine ((hp.add hprod).sub hP).congr (fun z => ?_) (fun _ => rfl)
    change p z - 1 + p z / A * E z - (P z - 1) = _
    field_simp
    ring
  refine ((isBigO_refl L l).mul hsub).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [(tendsto_norm_sector α).eventually_ge_atTop (2 : ℝ),
    eventually_mul_mem_slitPlane_sector hγ hδ] with z hz hslit
  rw [spheroidalRadial_hankel_eq hj hmn hγ hz hslit, spheroidalPsi_hankel_eq hj hslit]
  change L z * (p z / A * (A + E z) - P z) = L z * (p z / A) * (A + E z) - L z * P z
  ring

/-- Compare the leading Hankel wave with the spherical wave. -/
private lemma radialHankelLeading_isBigO_psi {j n : ℕ} (hj : j = 3 ∨ j = 4)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    let s : ℂ := if j = 3 then I else -I
    (fun z : ℂ => radialHankelLeading n s (γ * z)) =O[DLMF.Core.sector (π - δ)]
      (fun z : ℂ => spheroidalPsi j n (γ * z)) := by
  let α := π - δ
  let s : ℂ := if j = 3 then I else -I
  have hs : ‖s‖ = 1 := by rcases hj with rfl | rfl <;> simp [s]
  have hP := (hankelPolynomial_inv_real_mul_sub_one_isBigO n hγ hs α).trans_tendsto
    (tendsto_inv_sector α)
  have hn : Tendsto (fun z : ℂ => ‖hankelPolynomial s n ((γ : ℂ) * z)⁻¹ - 1‖)
      (DLMF.Core.sector α) (𝓝 0) := by
    simpa only [norm_zero] using hP.norm
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hn.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_mul_mem_slitPlane_sector hγ hδ] with z hz hslit
  let P := hankelPolynomial s n ((γ : ℂ) * z)⁻¹
  let L := radialHankelLeading n s ((γ : ℂ) * z)
  have hPt : 1 / 2 ≤ ‖P‖ := by
    have hb := norm_add_le (1 - P) P
    rw [sub_add_cancel, norm_one, norm_sub_rev] at hb
    change ‖P - 1‖ ≤ 1 / 2 at hz
    linarith
  change ‖L‖ ≤ 2 * ‖spheroidalPsi j n (γ * z)‖
  rw [spheroidalPsi_hankel_eq hj hslit]
  change ‖L‖ ≤ 2 * ‖L * P‖
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left hPt (norm_nonneg L)]

/-- Estimate the leading Hankel wave divided by the argument. -/
private lemma radialHankelLeading_mul_inv_isBigO {j n : ℕ} (hj : j = 3 ∨ j = 4)
    {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    let s : ℂ := if j = 3 then I else -I
    (fun z : ℂ => radialHankelLeading n s (γ * z) * z⁻¹) =O[DLMF.Core.sector α]
      (fun z : ℂ => z ^ (-2 : ℤ) * (Real.exp |((γ : ℂ) * z).im| : ℂ)) := by
  let s : ℂ := if j = 3 then I else -I
  have hs : ‖s‖ = 1 := by rcases hj with rfl | rfl <;> simp [s]
  refine IsBigO.of_bound γ⁻¹ (Eventually.of_forall fun z => ?_)
  change ‖radialHankelLeading n s (γ * z) * z⁻¹‖ ≤ _
  have hre : (s * ((γ : ℂ) * z)).re ≤ |((γ : ℂ) * z).im| := by
    rcases hj with rfl | rfl
    · simpa [s, Complex.mul_re] using neg_le_abs (((γ : ℂ) * z).im)
    · simpa [s, Complex.mul_re] using le_abs_self (((γ : ℂ) * z).im)
  simp only [radialHankelLeading, norm_mul, norm_pow, norm_neg, hs, one_pow, one_mul, norm_div,
    norm_exp, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hγ, zpow_neg, zpow_ofNat]
  rw [abs_of_pos (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr hre
  rw [div_eq_mul_inv, mul_inv]
  calc
    _ = γ⁻¹ * ‖z‖⁻¹ ^ 2 * Real.exp (s * ((γ : ℂ) * z)).re := by ring
    _ ≤ _ := by
      simpa only [inv_pow, mul_assoc] using
        mul_le_mul_of_nonneg_left he (show 0 ≤ γ⁻¹ * ‖z‖⁻¹ ^ 2 by positivity)

/-- **Asymptotic behaviour** (DLMF 30.11.6, `j = 1, 2`, corrected): for real `γ > 0`, as
`z → ∞` in `|ph z| ≤ π - δ`, `S^{m(j)}_n(z, γ) = ψ^{(j)}_n(γz) + O(z⁻² e^{|ℑ(γz)|})`. DLMF prints
`e^{|ℑz|}`, which is wrong for `γ > 1` (see the module docstring). -/
@[dlmf 30.11.E6]
theorem spheroidalRadial_isBigO_one_two {j n m : ℕ} (hmn : m ≤ n) {γ δ : ℝ} (hγ : 0 < γ)
    (hδ : 0 < δ) (hj : j = 1 ∨ j = 2) :
    (fun z : ℂ => spheroidalRadial j n m z γ - spheroidalPsi j n (γ * z))
        =O[DLMF.Core.sector (π - δ)]
      (fun z : ℂ => z ^ (-2 : ℤ) * Real.exp |(γ * z).im|) := by
  let α := π - δ
  let E : ℕ → ℂ → ℂ := fun k z => spheroidalRadial k n m z γ - spheroidalPsi k n (γ * z)
  let F : ℂ → ℂ := fun z => z ^ (-2 : ℤ) * (Real.exp |((γ : ℂ) * z).im| : ℂ)
  have hE (k : ℕ) (hk : k = 3 ∨ k = 4) : E k =O[DLMF.Core.sector α] F :=
    (spheroidalRadial_hankel_sub_isBigO hk hmn hγ hδ).trans
      (radialHankelLeading_mul_inv_isBigO hk hγ α)
  have hγ2 : (((γ : ℂ) ^ 2).im = 0) := by rw [← ofReal_pow, ofReal_im]
  have hLarge := (tendsto_norm_sector α).eventually_ge_atTop (2 : ℝ)
  have hslit := eventually_mul_mem_slitPlane_sector hγ hδ
  rcases hj with rfl | rfl
  · refine ((hE 3 (Or.inl rfl)).add (hE 4 (Or.inr rfl))).const_mul_left (1 / 2 : ℂ) |>.congr' ?_
      (EventuallyEq.rfl)
    filter_upwards [hLarge, hslit] with z hZ hS
    obtain ⟨h3, h4⟩ := spheroidalRadial_three_four hmn (ofReal_ne_zero.mpr hγ.ne') hγ2
      (by linarith : 1 < ‖z‖) hS
    obtain ⟨h3', h4'⟩ := spheroidalPsi_three_four n hS
    change (1 / 2 : ℂ) * (E 3 z + E 4 z) = E 1 z
    simp only [E, h3, h4, h3', h4']
    ring
  · refine ((hE 3 (Or.inl rfl)).sub (hE 4 (Or.inr rfl))).const_mul_left (-(I / 2)) |>.congr' ?_
      (EventuallyEq.rfl)
    filter_upwards [hLarge, hslit] with z hZ hS
    obtain ⟨h3, h4⟩ := spheroidalRadial_three_four hmn (ofReal_ne_zero.mpr hγ.ne') hγ2
      (by linarith : 1 < ‖z‖) hS
    obtain ⟨h3', h4'⟩ := spheroidalPsi_three_four n hS
    change -(I / 2) * (E 3 z - E 4 z) = E 2 z
    simp only [E, h3, h4, h3', h4']
    ring_nf
    rw [I_sq]
    ring

/-- **Asymptotic behaviour** (DLMF 30.11.6, `j = 3, 4`): for real `γ > 0`, as `z → ∞` in
`|ph z| ≤ π - δ`, `S^{m(j)}_n(z, γ) = ψ^{(j)}_n(γz)(1 + O(z⁻¹))`. -/
@[dlmf 30.11.E6]
theorem spheroidalRadial_isBigO_three_four {j n m : ℕ} (hmn : m ≤ n) {γ δ : ℝ} (hγ : 0 < γ)
    (hδ : 0 < δ) (hj : j = 3 ∨ j = 4) :
    (fun z : ℂ => spheroidalRadial j n m z γ - spheroidalPsi j n (γ * z))
        =O[DLMF.Core.sector (π - δ)]
      (fun z : ℂ => spheroidalPsi j n (γ * z) * z⁻¹) :=
  (spheroidalRadial_hankel_sub_isBigO hj hmn hγ hδ).trans
    ((radialHankelLeading_isBigO_psi hj hγ hδ).mul (isBigO_refl _ _))

/-! ### §30.11(vi) Integral representation -/

open DLMF.Bessel DLMF.Legendre DLMF.OrthogonalPolynomials MeasureTheory

/-- Endpoint behavior of the iterated derivatives of the spheroidal weight. -/
private lemma iteratedDeriv_spheroidalWeight_endpoint {degree k : ℕ} (h : k < degree)
    {u : ℝ} (hu : u = -1 ∨ u = 1) :
    iteratedDeriv k (fun x : ℝ => (1 - x ^ 2) ^ degree) u = 0 := by
  have hpow : k + (degree - k) = degree := by omega
  have hpos : degree - k ≠ 0 := by omega
  have hu' : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hfactor (x : ℝ) : (1 - x ^ 2) ^ degree =
      (x - u) ^ (k + (degree - k)) * (-(x + u)) ^ degree := by
    rw [hpow, ← mul_pow]
    congr 1
    nlinarith
  obtain ⟨_, _, hderiv⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (fun z : ℝ => (((analyticAt_id.add analyticAt_const).neg).pow degree :
      AnalyticAt ℝ (fun x : ℝ => (-(x + u)) ^ degree) z)) hfactor
  rw [hderiv, sub_self, zero_pow hpos, zero_mul]

/-- Integrate an exponential against iterated derivatives of the weight. -/
private lemma integral_cexp_mul_iteratedDeriv_spheroidalWeight (w : ℂ) (degree : ℕ) {k : ℕ}
    (hk : k ≤ degree) :
    (∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
      (iteratedDeriv k (fun t : ℝ => (1 - t ^ 2) ^ degree) x : ℝ)) =
      (I * w) ^ k * ∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) * ((1 - x ^ 2) ^ degree : ℝ) := by
  let E : ℝ → ℂ := fun x => exp (-(I * w * x))
  let F : ℝ → ℝ := fun x => (1 - x ^ 2) ^ degree
  change (∫ x in (-1 : ℝ)..1, E x * (iteratedDeriv k F x : ℝ)) = _
  have hE : Continuous E := by fun_prop
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by fun_prop
  have hE' (x : ℝ) : HasDerivAt E (-(I * w) * E x) x := by
    simpa [E, ofReal_one, Pi.neg_apply, mul_comm] using
      (((hasDerivAt_id x).ofReal_comp.const_mul (I * w)).neg.cexp)
  induction k with
  | zero => simp [F, E]
  | succ k ih =>
    have hF' (j : ℕ) : Continuous fun x : ℝ => ((iteratedDeriv j F x : ℝ) : ℂ) :=
      continuous_ofReal.comp (hF.continuous_iteratedDeriv j (by exact_mod_cast le_top))
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => ((iteratedDeriv k F t : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) F x : ℝ) : ℂ) x := by
      rw [iteratedDeriv_succ]
      have hd := hF.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _) x
      exact hd.hasDerivAt.ofReal_comp
    have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hE.continuousOn (hF' k).continuousOn (fun x _ => hE' x) (fun x _ => hd x)
      ((continuous_const.mul hE).intervalIntegrable (-1) 1)
      ((hF' (k + 1)).intervalIntegrable (-1) 1)
    have hn := iteratedDeriv_spheroidalWeight_endpoint (show k < degree by omega)
      (u := -1) (Or.inl rfl)
    have hp := iteratedDeriv_spheroidalWeight_endpoint (show k < degree by omega)
      (u := 1) (Or.inr rfl)
    rw [show iteratedDeriv k F (-1) = 0 from hn, show iteratedDeriv k F 1 = 0 from hp,
      ofReal_zero, mul_zero, mul_zero, sub_zero, zero_sub] at hb
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hb
    rw [hb, ih (by omega), pow_succ]
    ring

/-- Analytic dependence of the weighted exponential integral on its parameter. -/
private lemma analyticAt_integral_spheroidalWeight (degree : ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => ∫ x in (-1 : ℝ)..1,
      exp (-(I * w * x)) * ((1 - x ^ 2) ^ degree : ℝ)) w := by
  let W : ℝ → ℂ := fun x => ((1 - x ^ 2) ^ degree : ℝ)
  let clipped : ℝ → ℝ := fun x => max (-1) (min 1 x)
  let φ : ℝ → ℂ := fun x => clipped x
  let K : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  have hw : Integrable W μ := by
    simpa only [μ, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      ((by fun_prop : Continuous W).intervalIntegrable (μ := volume) (-1) 1).def'.integrable
  have H (v : ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => exp (-(I * p.1 * p.2))) (w, v) :=
    (((analyticAt_const.fun_mul analyticAt_fst).fun_mul analyticAt_snd).neg).cexp
  have hφ : Continuous φ := continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id))
  have h := TauCeti.analyticAt_integral_smul (μ := μ) (g := W) hK hφ
    (fun x => ⟨clipped x, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩)
    (fun v _ => H v) hw
  convert h using 1
  ext v
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-1 : ℝ) 1) measurableSet_Ioc] with x hx
  simp [φ, clipped, min_eq_right hx.2, max_eq_right hx.1.le, W, smul_eq_mul, mul_comm]


/-- Real-argument integral formula for the spherical wave of the first kind. -/
private lemma spheroidalPsi_one_eq_integral_ofReal {degree : ℕ} (z : ℝ) (hz : 0 < z) :
    spheroidalPsi 1 degree z = (z : ℂ) ^ degree / (2 ^ (degree + 1) * (degree.factorial : ℂ)) *
      ∫ x in (-1 : ℝ)..1, exp (-(I * (z : ℂ) * x)) * ((1 - x ^ 2) ^ degree : ℝ) := by
  have hs : (z : ℂ) ∈ slitPlane := Or.inl (by simpa using hz)
  have hν : -1 / 2 < ((degree : ℂ) + 1 / 2).re := by
    simp [add_re]
    linarith [Nat.cast_nonneg (α := ℝ) degree]
  have hπ : 0 ≤ π / (2 * z) := by positivity
  have h2 : 0 < z / 2 := by positivity
  have hint : (∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ ((degree : ℂ) + 1 / 2 - 1 / 2) *
      exp (I * (z : ℂ) * t)) = ∫ t in (-1 : ℝ)..1,
        exp (-(I * (z : ℂ) * t)) * ((1 - t ^ 2) ^ degree : ℝ) := by
    let f : ℝ → ℂ := fun t => exp (-(I * (z : ℂ) * t)) * ((1 - t ^ 2) ^ degree : ℝ)
    change _ = (∫ t in (-1 : ℝ)..1, f t)
    have hflip : (∫ t in (-1 : ℝ)..1, f (-t)) = (∫ t in (-1 : ℝ)..1, f t) := by
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (f := f) (a := (-1 : ℝ)) (b := 1))
    rw [← hflip]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [add_sub_cancel_right, Complex.cpow_natCast]
    simp only [f, ofReal_neg, neg_sq, mul_neg, neg_neg]
    push_cast
    ring
  have hG : Gamma ((degree : ℂ) + 1 / 2 + 1 / 2) = (degree.factorial : ℂ) := by
    rw [show (degree : ℂ) + 1 / 2 + 1 / 2 = (degree : ℂ) + 1 by ring,
      Complex.Gamma_nat_eq_factorial]
  rw [spheroidalPsi_one_eq degree hs, besselJ_eq_poisson_integral hν, hG, hint, ← mul_assoc]
  change _ = _ / _ * _
  congr 1
  have hC : (π : ℂ) / (2 * (z : ℂ)) = ((π / (2 * z) : ℝ) : ℂ) := by push_cast; rfl
  have hD : (z : ℂ) / 2 = ((z / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hC, hD, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (degree : ℂ) + ((1 / 2 : ℝ) : ℂ) = (((degree : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow hπ, ← ofReal_cpow h2.le]
  have hre : (π / (2 * z)) ^ (1 / 2 : ℝ) * ((z / 2) ^ ((degree : ℝ) + 1 / 2) /
      (Real.sqrt π * (degree.factorial : ℝ))) =
      z ^ degree / (2 ^ (degree + 1) * (degree.factorial : ℝ)) := by
    rw [Real.rpow_add h2, Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (π / (2 * z)) * Real.sqrt (z / 2) = Real.sqrt π / 2 := by
      rw [← Real.sqrt_mul hπ, show π / (2 * z) * (z / 2) = π / 4 by field_simp; ring,
        Real.sqrt_div Real.pi_pos.le]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show Real.sqrt (π / (2 * z)) * ((z / 2) ^ degree * Real.sqrt (z / 2) /
      (Real.sqrt π * (degree.factorial : ℝ))) =
        (Real.sqrt (π / (2 * z)) * Real.sqrt (z / 2)) * (z / 2) ^ degree /
          (Real.sqrt π * (degree.factorial : ℝ)) by ring,
      hsq, div_pow, pow_succ]
    have hπ0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  exact_mod_cast hre

/-- Complex-argument integral formula for the spherical wave of the first kind. -/
private lemma spheroidalPsi_one_eq_integral {degree : ℕ} (w : ℂ) :
    spheroidalPsi 1 degree w = w ^ degree / (2 ^ (degree + 1) * (degree.factorial : ℂ)) *
      ∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) * ((1 - x ^ 2) ^ degree : ℝ) := by
  let H : ℂ → ℂ := fun z => z ^ degree / (2 ^ (degree + 1) * (degree.factorial : ℂ)) *
    ∫ x in (-1 : ℝ)..1, exp (-(I * z * x)) * ((1 - x ^ 2) ^ degree : ℝ)
  have hH : AnalyticOnNhd ℂ H univ := fun z _ =>
    ((analyticAt_id.pow degree).div_const).fun_mul (analyticAt_integral_spheroidalWeight degree z)
  have hJ : AnalyticOnNhd ℂ (spheroidalPsi 1 degree) univ := by
    intro z _
    have he : spheroidalPsi 1 degree = sphericalJ degree := by
      funext v
      simp [spheroidalPsi_def]
    rw [he]
    exact (by fun_prop : AnalyticAt ℂ (fun v : ℂ => (Real.sqrt π : ℂ) * v ^ degree /
      (2 ^ (degree + 1))) z).fun_mul
      ((analyticAt_regularized0F1 ((degree : ℂ) + 3 / 2) _).comp (by fun_prop))
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), spheroidalPsi 1 degree z = H z := by
    refine (Complex.tendsto_ofReal_nhdsNE 1).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with z hz
    exact spheroidalPsi_one_eq_integral_ofReal z hz
  exact hJ.eqOn_of_preconnected_of_frequently_eq hH isPreconnected_univ (mem_univ 1)
    hfreq (mem_univ w)


/-- Convert the weighted Legendre jet into a derivative of the weight. -/
private lemma weight_mul_jet_eq {degree m : ℕ} (hm : m ≤ degree) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (((1 - x ^ 2) ^ m * (LegendreAddition.jet degree m x).re : ℝ) : ℂ) =
      ((degree + m).factorial : ℂ) /
        ((degree.factorial : ℂ) * 2 ^ m * (-2) ^ (degree - m) * ((degree - m).factorial : ℂ)) *
      (iteratedDeriv (degree - m) (fun u : ℝ => (1 - u ^ 2) ^ degree) x : ℝ) := by
  let r := degree - m
  have hm' : -1 < (m : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg _)
  have hsum : (m : ℝ) + (r : ℝ) = degree := by dsimp [r]; rw [Nat.cast_sub hm]; ring
  have hweight : (fun t : ℝ => (1 - t) ^ ((m : ℝ) + (r : ℝ)) *
      (1 + t) ^ ((m : ℝ) + (r : ℝ))) = fun t : ℝ => (1 - t ^ 2) ^ degree := by
    funext t
    rw [hsum, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
    congr 1
    ring
  have hdenom : (1 - (x : ℂ)) ^ m * (1 + (x : ℂ)) ^ m = ((1 - (x : ℂ) ^ 2) ^ m) := by
    rw [← mul_pow]
    congr 1
    ring
  have hne : 1 - (x : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    nlinarith [hx.1, hx.2]
  rw [ofReal_mul, ← jet_ofReal_eq_re, LegendreAddition.jet_eq_jacobi degree m hm,
    pochhammer_nat_succ_eq_factorial_div, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
    jacobi_rodrigues hm' hm' r hx, hweight,
    ← iteratedDeriv_eq_iterate]
  rw [show (1 - (x : ℂ)) ^ ((m : ℝ) : ℂ) = (1 - (x : ℂ)) ^ m by push_cast; simp,
    show (1 + (x : ℂ)) ^ ((m : ℝ) : ℂ) = (1 + (x : ℂ)) ^ m by push_cast; simp,
    mul_assoc ((-2 : ℂ) ^ r * r.factorial), hdenom]
  push_cast
  field_simp
  ring

/-- Evaluate the scaled Fourier integral of the weighted jet. -/
private lemma mul_integral_cexp_mul_weight_jet (w : ℂ) {degree m : ℕ} (hm : m ≤ degree) :
    w ^ m * (∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
      ((1 - x ^ 2) ^ m * (LegendreAddition.jet degree m x).re : ℝ)) =
      2 * (((degree + m).factorial : ℂ) / (degree - m).factorial) * (-I) ^ (degree - m) *
        spheroidalPsi 1 degree w := by
  let r := degree - m
  let C : ℂ := ((degree + m).factorial : ℂ) /
    ((degree.factorial : ℂ) * 2 ^ m * (-2) ^ r * (r.factorial : ℂ))
  have he : (∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
      ((1 - x ^ 2) ^ m * (LegendreAddition.jet degree m x).re : ℝ)) =
      C * ∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
        (iteratedDeriv r (fun u : ℝ => (1 - u ^ 2) ^ degree) x : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
    rw [weight_mul_jet_eq hm hx]
    change exp (-(I * w * x)) * (C * _) = _
    ring
  rw [he, integral_cexp_mul_iteratedDeriv_spheroidalWeight w degree (show r ≤ degree by omega),
    spheroidalPsi_one_eq_integral]
  have hdeg : degree = m + r := by dsimp [r]; omega
  have hdeg' : degree + 1 = m + r + 1 := congrArg (· + 1) hdeg
  have hw : w ^ degree = w ^ m * w ^ r := by rw [← pow_add, ← hdeg]
  have h2 : (2 : ℂ) ^ (degree + 1) = 2 ^ m * 2 ^ r * 2 := by rw [hdeg', pow_succ, pow_add]
  have hratio : (I * w) ^ r = ((-2 : ℂ) ^ r) * ((-I) ^ r * w ^ r) / 2 ^ r := by
    rw [← mul_pow, ← mul_pow, ← div_pow]
    congr 1
    ring
  rw [hw, h2, hratio]
  simp only [C]
  field_simp
  ring


/-- One parity-compatible term of the Ferrers expansion. -/
private def ferrersExpansionTerm (n m : ℕ) (γ2 : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  let k := (j : ℤ) - ((n - m) / 2 : ℕ)
  let degree := n - 2 * ((n - m) / 2) + 2 * j
  ((-1 : ℝ) ^ k * (-1) ^ m) * spheroidalCoeff n m γ2 k *
    (LegendreAddition.jet degree m x).re

/-- Identify a Ferrers term with its weighted Legendre jet. -/
private lemma ferrersExpansionTerm_eq {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (j : ℕ) (x : ℝ) :
    let ν := n - 2 * ((n - m) / 2) + 2 * j
    ferrersExpansionTerm n m γ2 j x =
      (2 * (ν : ℝ) + 1) * ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (LegendreAddition.jet ν m y).re) * (LegendreAddition.jet ν m x).re := by
  let k := (j : ℤ) - ((n - m) / 2 : ℕ)
  let σ : ℝ := (-1) ^ k * (-1) ^ m
  have hσ : σ * σ = 1 := by
    dsimp only [σ]
    rw [mul_mul_mul_comm, ← mul_zpow, ← mul_pow]
    norm_num
  change σ * spheroidalCoeff n m γ2 k * _ = _
  rw [spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j]
  change σ * (σ * _) * _ = _
  rw [← mul_assoc, hσ, one_mul]

/-- Integrate the Ferrers expansion termwise. -/
private lemma hasSum_integral_ferrersExpansionTerm {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (w : ℂ) :
    HasSum (fun j : ℕ => ∫ x in (-1 : ℝ)..1,
      (exp (-(I * w * x)) * ((1 - x ^ 2) ^ m : ℝ)) * (ferrersExpansionTerm n m γ2 j x : ℂ))
      (∫ x in (-1 : ℝ)..1, (exp (-(I * w * x)) * ((1 - x ^ 2) ^ m : ℝ)) *
        ((spheroidalPsFactor n m γ2 x).re : ℂ)) := by
  let r : ℕ := (n - m) / 2
  let ν : ℕ → ℕ := fun j => n - 2 * r + 2 * j
  let f := ferrersExpansionTerm n m γ2
  let G : ℝ → ℝ := fun x => (spheroidalPsFactor n m γ2 x).re
  let E : ℝ → ℂ := fun x => exp (-(I * w * x)) * ((1 - x ^ 2) ^ m : ℝ)
  obtain ⟨u, hu, hb⟩ := exists_summable_spheroidalPsFactor_expansion_bound hmn γ2
  have hE : Continuous E := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
    (hE.continuousOn (s := Icc (-1 : ℝ) 1))).isBounded.exists_norm_le
  change HasSum (fun j => ∫ x in (-1 : ℝ)..1, E x * (f j x : ℂ))
      (∫ x in (-1 : ℝ)..1, E x * (G x : ℂ))
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => B * u j)
    (fun j => (hE.mul (continuous_ofReal.comp
      (continuous_const.mul (Complex.continuous_re.comp
        (OrthogonalityIntegrals.continuous_jet (ν j) m))))).aestronglyMeasurable)
    (fun j => ?_) ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hfj : |f j x| ≤ u j := by
      change |ferrersExpansionTerm n m γ2 j x| ≤ u j
      rw [ferrersExpansionTerm_eq hmn γ2 j x]
      exact hb j x hx'
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hB _ ⟨x, hx', rfl⟩) hfj (abs_nonneg _) ((norm_nonneg _).trans
      (hB _ ⟨x, hx', rfl⟩))
  · exact Eventually.of_forall fun x _ => hu.mul_left B
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hg : HasSum (fun j => f j x) (G x) := by
      convert hasSum_spheroidalPsFactor_expansion_Icc hmn γ2 hx' using 1
      exact funext fun j => ferrersExpansionTerm_eq hmn γ2 j x
    exact (Complex.hasSum_ofReal.mpr hg).mul_left (E x)

/-- Evaluate each scaled Fourier integral in the Ferrers expansion. -/
private lemma mul_integral_ferrersExpansionTerm_eq {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (w : ℂ)
    (j : ℕ) :
    let k := (j : ℤ) - ((n - m) / 2 : ℕ)
    I ^ (m + n) / 2 * (((n - m).factorial : ℂ) / (n + m).factorial) * w ^ m *
        (∫ x in (-1 : ℝ)..1, (exp (-(I * w * x)) * ((1 - x ^ 2) ^ m : ℝ)) *
          (ferrersExpansionTerm n m γ2 j x : ℂ)) =
      (spheroidalCoeffNeg n m γ2 k : ℂ) * spheroidalPsi 1 ((n : ℤ) + 2 * k).toNat w := by
  let r : ℕ := (n - m) / 2
  let e : ℕ → ℤ := fun j => (j : ℤ) - r
  let ν : ℕ → ℕ := fun j => n - 2 * r + 2 * j
  let a : ℕ → ℝ := fun j => spheroidalCoeff n m γ2 (e j)
  let σ : ℕ → ℝ := fun j => (-1) ^ e j * (-1) ^ m
  let f := ferrersExpansionTerm n m γ2
  let E : ℝ → ℂ := fun x => exp (-(I * w * x)) * ((1 - x ^ 2) ^ m : ℝ)
  let C : ℂ := I ^ (m + n) / 2 * (((n - m).factorial : ℂ) / (n + m).factorial)
  change C * w ^ m * (∫ x in (-1 : ℝ)..1, E x * (f j x : ℂ)) = _
  have hint : (∫ x in (-1 : ℝ)..1, E x * (f j x : ℂ)) =
      (σ j * a j : ℝ) * (∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
        ((1 - x ^ 2) ^ m * (LegendreAddition.jet (ν j) m x).re : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [E, f, ferrersExpansionTerm, σ, a, ν, e, r]
    push_cast
    ring
  have hν : m ≤ ν j := by dsimp [ν, r]; omega
  have he : (ν j : ℤ) = n + 2 * e j := by dsimp [ν, e, r]; omega
  have hν' : ((n : ℤ) + 2 * e j).toNat = ν j := by omega
  rw [hint, hν', spheroidalCoeffNeg_of_le γ2 (by dsimp [e]; omega),
    show ((n : ℤ) + m + 2 * e j).toNat = ν j + m by omega,
    show ((n : ℤ) - m + 2 * e j).toNat = ν j - m by omega]
  rw [show ∀ x y : ℂ, C * w ^ m * (x * y) = C * x * (w ^ m * y) by intros; ring,
    mul_integral_cexp_mul_weight_jet w hν]
  have hp := radialIntegral_phase hν he
  let term : ℂ := (((n - m).factorial : ℂ) * (ν j + m).factorial) /
    (((n + m).factorial : ℂ) * (ν j - m).factorial) * a j * spheroidalPsi 1 (ν j) w
  calc
    _ = (I ^ (m + n) * (-1 : ℂ) ^ e j * (-1 : ℂ) ^ m * (-I) ^ (ν j - m)) * term := by
      simp only [C, σ, term]
      push_cast
      field_simp
    _ = _ := by
      rw [hp, one_mul]
      simp only [term, a]
      push_cast
      rfl

/-- Sum the integrated expansion for the radial function of the first kind. -/
private lemma hasSum_spheroidalRadial_one_integral {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (w : ℂ) :
    HasSum (fun k : ℤ => (spheroidalCoeffNeg n m γ2 k : ℂ) *
      spheroidalPsi 1 ((n : ℤ) + 2 * k).toNat w)
      (I ^ (m + n) / 2 * (((n - m).factorial : ℂ) / (n + m).factorial) * w ^ m *
        ∫ x in (-1 : ℝ)..1, exp (-(I * w * x)) *
          ((1 - x ^ 2) ^ m * (spheroidalPsFactor n m γ2 x).re : ℝ)) := by
  let r : ℕ := (n - m) / 2
  let e : ℕ → ℤ := fun j => (j : ℤ) - r
  let C : ℂ := I ^ (m + n) / 2 * (((n - m).factorial : ℂ) / (n + m).factorial)
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hzero (k : ℤ) (hk : k ∉ range e) :
      (spheroidalCoeffNeg n m γ2 k : ℂ) * spheroidalPsi 1 ((n : ℤ) + 2 * k).toNat w = 0 := by
    have hlt : ¬ -(r : ℤ) ≤ k := by
      intro hge
      apply hk
      exact ⟨(k + (r : ℤ)).toNat, by dsimp [e]; omega⟩
    rw [spheroidalCoeffNeg_def, ite_eq_right (show ¬ -(((n - m) / 2 : ℕ) : ℤ) ≤ k from hlt),
      ofReal_zero, zero_mul]
  apply (hinj.hasSum_iff hzero).mp
  convert (hasSum_integral_ferrersExpansionTerm hmn γ2 w).mul_left (C * w ^ m) using 1
  · exact funext fun j => (mul_integral_ferrersExpansionTerm_eq hmn γ2 w j).symm
  · congr 1
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring


/-- The first radial integral identity holds for all complex arguments and nonzero
`γ`, with angular parameter `Re (γ²)` and the totalized principal power. This is
stronger than DLMF, which assumes real `γ²` and an argument off the cut. -/
@[dlmf 30.11.E12 "stronger than DLMF: all arguments with the totalized power"]
theorem spheroidalRadial_one_integral' {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0) :
    spheroidalANeg n m (γ ^ 2).re * spheroidalRadial 1 n m z γ =
      1 / 2 * I ^ (m + n) * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial) * z ^ m *
        (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (-(I * γ * z * t)) *
          (((1 - t ^ 2) ^ ((m : ℝ) / 2) * spheroidalPs n m t (γ ^ 2).re : ℝ) : ℂ) := by
  let γ2 := (γ ^ 2).re
  let P := fun t : ℝ => (spheroidalPsFactor n m γ2 t).re
  have hA : (spheroidalANeg n m γ2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn γ2)
  have hs := hasSum_spheroidalRadial_one_integral hmn γ2 (γ * z)
  have hIntegral : (∫ x in (-1 : ℝ)..1, exp (-(I * (γ * z) * x)) *
      ((1 - x ^ 2) ^ m * P x : ℝ)) =
      ∫ x in (-1 : ℝ)..1, exp (-(I * γ * z * x)) *
        ((1 - x ^ 2) ^ ((m : ℝ) / 2) * spheroidalPs n m x γ2 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
    have hx0 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [← mul_assoc I γ z, spheroidalPs, ← mul_assoc, ← Real.rpow_add hx0,
      add_halves, Real.rpow_natCast]
  simp only [γ2] at hA hs hIntegral
  unfold spheroidalRadial
  rw [hs.tsum_eq, hIntegral, mul_pow]
  field_simp [hA]

/-- **Integral representation** (DLMF 30.11.12): for `z ∈ ℂ ∖ (-∞, 1]`,
`A^{-m}_n(γ²) S^{m(1)}_n(z, γ) = ½ i^{m+n} γ^m (n-m)!/(n+m)! z^m (1-z⁻²)^{m/2}
  ∫_{-1}^1 e^{-iγzt} (1-t²)^{m/2} 𝖯s^m_n(t, γ²) dt`. -/
@[dlmf 30.11.E12]
theorem spheroidalRadial_one_integral {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (_hγ2 : (γ ^ 2).im = 0) (_hz : z ∈ spheroidalCutPlane) :
    spheroidalANeg n m (γ ^ 2).re * spheroidalRadial 1 n m z γ =
      1 / 2 * I ^ (m + n) * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial) * z ^ m *
        (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (-(I * γ * z * t)) *
          (((1 - t ^ 2) ^ ((m : ℝ) / 2) * spheroidalPs n m t (γ ^ 2).re : ℝ) : ℂ) := by
  exact spheroidalRadial_one_integral' hmn hγ

/-! ### Differential equation of the radial functions -/

/-- Power prefactor relating a regular factor to a radial solution. -/
private def spheroidalRadialPrefactor (m : ℕ) (z : ℂ) : ℂ :=
  z ^ m * (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)

/-- Derivative of the principal radial prefactor. -/
private lemma hasDerivAt_spheroidalRadialPrefactor (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hq : 1 - z ^ (-2 : ℤ) ∈ slitPlane) :
    HasDerivAt (spheroidalRadialPrefactor m)
      (- ((m : ℂ) * z) / (1 - z ^ 2) * spheroidalRadialPrefactor m z) z := by
  have he := one_sub_sq_ne_zero_of_mem_spheroidalRadialPrefactorDomain ⟨hz, hq⟩
  have hp := hasDerivAt_zpow (m : ℤ) z (Or.inl hz)
  have hp' : HasDerivAt (fun z : ℂ => z ^ m) ((m : ℂ) * z ^ m / z) z := by
    simpa [zpow_sub_one₀ hz, div_eq_mul_inv, mul_assoc] using hp
  have h := hp'.mul (hasDerivAt_spheroidalRadialPower m hz hq)
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [spheroidalRadialPrefactor]
  field_simp [he]
  ring

/-- Factorization of the first radial function using the principal prefactor. -/
private lemma spheroidalRadial_one_eq_prefactor {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ}
    (hγ2 : (γ ^ 2).im = 0) :
    spheroidalRadial 1 n m z γ = spheroidalRadialPrefactor m z *
      ((-1 : ℂ) ^ m * spheroidalK n m γ * spheroidalPsFactor n m (γ ^ 2).re z) := by
  let γ2 := (γ ^ 2).re
  let A : ℂ := spheroidalANeg n m γ2
  let G := spheroidalPsFactor n m γ2
  let F := spheroidalFourierMoment γ m G 0
  let C := I ^ (m + n) / 2 * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial)
  let p := (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)
  have hA : A ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn γ2)
  have hF : C * F z = (-1 : ℂ)^m * spheroidalK n m γ * A * G z :=
    spheroidalFourierMoment_scaled_eq hmn hγ2 z
  have hs := hasSum_spheroidalRadial_one_integral hmn γ2 (γ * z)
  have hInt : (∫ x in (-1 : ℝ)..1, exp (-(I * (γ * z) * x)) *
      ((1 - x ^ 2) ^ m * (G x).re : ℝ)) = F z := by
    change _ = spheroidalFourierMoment γ m G 0 z
    rw [spheroidalFourierMoment]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hG : (((G x).re : ℝ) : ℂ) = G x :=
      Complex.ext (by simp) (by simp [(spheroidalPsFactor_spec hmn γ2).real x, G])
    rw [ofReal_mul, hG, pow_zero, mul_one, show z * -(I * γ * (x : ℂ)) = -(I * (γ * z) * x) by ring]
    ring
  unfold spheroidalRadial
  rw [← show A = (spheroidalANeg n m (γ ^ 2).re : ℂ) from rfl, hs.tsum_eq, hInt, mul_pow]
  calc
    _ = (z ^ m * p) / A * (C * F z) := by dsimp [p, C]; ring
    _ = _ := by
      rw [hF]
      change _ = (z ^ m * p) * ((-1 : ℂ)^m * spheroidalK n m γ * G z)
      field_simp [hA]

/-- Constant multiples preserve the spheroidal factor equation. -/
private lemma isSpheroidalFactor_const_mul {m : ℕ} {γ2 lam : ℝ} {g : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 lam g) (c : ℂ) :
    IsSpheroidalFactor m γ2 lam (fun z => c * g z) := by
  obtain ⟨hd, hs⟩ := isSpheroidalFactor_iff.mp hg
  obtain ⟨h1, h2, _⟩ := isFactorSolution_linear_combination hd hd hs hs c 0
  exact isSpheroidalFactor_iff.mpr ⟨by simpa using h1, by simpa using h2⟩

/-- The first radial function satisfies the spheroidal equation. -/
private lemma isSpheroidalSolutionOn_spheroidalRadial_one {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ2 : (γ ^ 2).im = 0) :
    IsSpheroidalSolutionOn (spheroidalEigenvalue n m (γ ^ 2).re) (γ ^ 2).re m
      spheroidalRadialPrefactorDomain (fun z => spheroidalRadial 1 n m z γ) := by
  have hG := isSpheroidalFactor_const_mul (spheroidalPsFactor_spec hmn (γ ^ 2).re).factor
    ((-1 : ℂ)^m * spheroidalK n m γ)
  have hU := isOpen_spheroidalRadialPrefactorDomain
  have hU1 (z : ℂ) (hz : z ∈ spheroidalRadialPrefactorDomain) : 1 - z ^ 2 ≠ 0 :=
    one_sub_sq_ne_zero_of_mem_spheroidalRadialPrefactorDomain hz
  have hP (z : ℂ) (hz : z ∈ spheroidalRadialPrefactorDomain) :=
    hasDerivAt_spheroidalRadialPrefactor m hz.1 hz.2
  exact (isSpheroidalSolutionOn_mul_of_isSpheroidalFactor hG hU hU1 hP).congr hU
    (fun z _ => (spheroidalRadial_one_eq_prefactor hmn hγ2 (z := z)).symm)

/-- **The radial functions solve 30.2.1** (DLMF 30.11.3) with `μ = m`, `λ = λ^m_n(γ²)`, on the
open set where the principal powers in 30.11.1, 30.11.3 are analytic: `1 - z⁻²` off `(-∞, 0]`,
and, for `j = 2, 3, 4`, `|z| > 1` and `γz` off `(-∞, 0]`. -/
@[dlmf 30.11.E3]
theorem isSpheroidalSolutionOn_spheroidalRadial {j n m : ℕ} (hmn : m ≤ n)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) (hj : j ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    IsSpheroidalSolutionOn (spheroidalEigenvalue n m (γ ^ 2).re) (γ ^ 2).re m
      {z : ℂ | z ≠ 0 ∧ 1 - z ^ (-2 : ℤ) ∈ slitPlane ∧
        (j = 1 ∨ (1 < ‖z‖ ∧ γ * z ∈ slitPlane))}
      (fun z => spheroidalRadial j n m z γ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | hj
  · simpa only [true_or, and_true, spheroidalRadialPrefactorDomain] using
      isSpheroidalSolutionOn_spheroidalRadial_one hmn hγ2
  have hj1 : j ≠ 1 := by rcases hj with rfl | rfl | rfl <;> decide
  convert isSpheroidalSolutionOn_spheroidalRadial_oscillatory hj hmn hγ hγ2 using 1
  ext z
  simp only [spheroidalRadialPrefactorDomain, spheroidalRadialOscillatoryDomain, mem_inter_iff,
    mem_ofPred_eq, hj1, false_or, and_assoc]

/-! ### §30.11(iv) Wronskian -/

/-- Weighted Wronskian identity for the third and fourth radial functions. -/
private lemma weighted_wronskian_spheroidalRadial_three_four {n m : ℕ} (hmn : m ≤ n) {γ z : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) (hz : z ∈ spheroidalRadialOscillatoryDomain γ) :
    (1 - z ^ 2) * (spheroidalRadial 3 n m z γ * deriv (fun z => spheroidalRadial 4 n m z γ) z -
      deriv (fun z => spheroidalRadial 3 n m z γ) z * spheroidalRadial 4 n m z γ) = 2 * I / γ := by
  let U := spheroidalRadialOscillatoryDomain γ
  let W := fun z => (1 - z ^ 2) *
    (spheroidalRadial 3 n m z γ * deriv (fun z => spheroidalRadial 4 n m z γ) z -
      deriv (fun z => spheroidalRadial 3 n m z γ) z * spheroidalRadial 4 n m z γ)
  have hU : IsOpen U := isOpen_spheroidalRadialOscillatoryDomain γ
  have hu : IsPreconnected U := isPreconnected_spheroidalRadialOscillatoryDomain hγ
  have h' (j : ℕ) (hj : j ∈ ({1, 2, 3, 4} : Finset ℕ)) :
      IsSpheroidalSolutionOn (spheroidalEigenvalue n m (γ ^ 2).re) (γ ^ 2).re m U
        (fun z => spheroidalRadial j n m z γ) := by
    refine (isSpheroidalSolutionOn_spheroidalRadial hmn hγ hγ2 hj).mono fun w hw => ?_
    have hw0 : w ≠ 0 := (mul_ne_zero_iff.mp (slitPlane_ne_zero hw.2)).2
    exact ⟨hw0, one_sub_zpow_neg_two_mem_slitPlane hw.1, Or.inr hw⟩
  have hconst (y : ℂ) (hy : y ∈ U) : W z = W y :=
    isSpheroidalSolutionOn_wronskian_const hU hu (h' 3 (by decide)) (h' 4 (by decide)) hz hy
  have hEv : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioi (0 : ℝ) ∩ Iio (radialHankelAmplitudeRadius γ) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (radialHankelAmplitudeRadius_pos hγ)))
  have he : (fun _ : ℝ => W z) =ᶠ[𝓝[>] 0] fun u : ℝ => radialHankelWronskianAtInverse n m γ u := by
    filter_upwards [hEv] with u hu
    let y := (γ * (u : ℂ))⁻¹
    obtain ⟨hy, hγy⟩ := mem_spheroidalRadialOscillatoryDomain_of_inv hγ hu.1 hu.2
    have hyU : y ∈ U := ⟨lt_trans (by norm_num) hy, hγy⟩
    rw [hconst y hyU, show W y = _ from
      weighted_wronskian_spheroidalRadial_three_four_eq hmn hγ hγ2 hy hγy]
    congr 1
    dsimp [y]
    simp [mul_comm, hγ]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he)
    (tendsto_radialHankelWronskianAtInverse hmn hγ hγ2)

/-- Recover the ordinary Wronskian of the third and fourth radial functions. -/
private lemma wronskian_spheroidalRadial_three_four_eq_mul {n m : ℕ} (hmn : m ≤ n)
    {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) (hz : z ∈ spheroidalRadialOscillatoryDomain γ) :
    spheroidalRadial 3 n m z γ * deriv (fun t => spheroidalRadial 4 n m t γ) z -
      deriv (fun t => spheroidalRadial 3 n m t γ) z * spheroidalRadial 4 n m z γ =
      (-2 * I) * (spheroidalRadial 1 n m z γ * deriv (fun t => spheroidalRadial 2 n m t γ) z -
        deriv (fun t => spheroidalRadial 1 n m t γ) z * spheroidalRadial 2 n m z γ) := by
  let U := spheroidalRadialOscillatoryDomain γ
  let F := fun z => spheroidalRadial 1 n m z γ
  let G := fun z => spheroidalRadial 2 n m z γ
  have hU : IsOpen U := isOpen_spheroidalRadialOscillatoryDomain γ
  have hFG (j : ℕ) (hj : j ∈ ({1, 2, 3, 4} : Finset ℕ)) :
      DifferentiableAt ℂ (fun z => spheroidalRadial j n m z γ) z :=
    (isSpheroidalSolutionOn_spheroidalRadial hmn hγ hγ2 hj).differentiableAt z
      ⟨(mul_ne_zero_iff.mp (slitPlane_ne_zero hz.2)).2,
        one_sub_zpow_neg_two_mem_slitPlane hz.1, Or.inr hz⟩
  have he₃ : (fun w => spheroidalRadial 3 n m w γ) =ᶠ[𝓝 z] fun w => F w + I * G w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (spheroidalRadial_three_four hmn hγ hγ2 hw.1 hw.2).1
  have he₄ : (fun w => spheroidalRadial 4 n m w γ) =ᶠ[𝓝 z] fun w => F w - I * G w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (spheroidalRadial_three_four hmn hγ hγ2 hw.1 hw.2).2
  have hdF := (hFG 1 (by decide)).hasDerivAt
  have hdG := (hFG 2 (by decide)).hasDerivAt.const_mul I
  rw [he₃.deriv_eq, he₄.deriv_eq, he₃.eq_of_nhds, he₄.eq_of_nhds]
  change (F z + I * G z) * deriv (fun z => F z - I * G z) z -
    deriv (fun z => F z + I * G z) z * (F z - I * G z) = _
  have hD₃ : HasDerivAt (fun z => F z + I * G z) (deriv F z + I * deriv G z) z :=
    (hdF.add hdG).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hD₄ : HasDerivAt (fun z => F z - I * G z) (deriv F z - I * deriv G z) z :=
    (hdF.sub hdG).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hD₃.deriv, hD₄.deriv]
  change (F z + I * G z) * (deriv F z - I * deriv G z) -
    (deriv F z + I * deriv G z) * (F z - I * G z) = (-2 * I) * (F z * deriv G z - deriv F z * G z)
  ring

/-- **Wronskian** (DLMF 30.11.7): `𝒲{S^{m(1)}_n(z, γ), S^{m(2)}_n(z, γ)} = 1/(γ(z²-1))`, for
`|z| > 1` with `1 - z⁻²` and `γz` off `(-∞, 0]`. -/
@[dlmf 30.11.E7]
theorem wronskian_spheroidalRadial {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (hγ2 : (γ ^ 2).im = 0) (hz : 1 < ‖z‖) (hz' : 1 - z ^ (-2 : ℤ) ∈ slitPlane)
    (hγz : γ * z ∈ slitPlane) :
    spheroidalRadial 1 n m z γ * deriv (fun t => spheroidalRadial 2 n m t γ) z -
        deriv (fun t => spheroidalRadial 1 n m t γ) z * spheroidalRadial 2 n m z γ =
      1 / (γ * (z ^ 2 - 1)) := by
  have h := weighted_wronskian_spheroidalRadial_three_four hmn hγ hγ2 ⟨hz, hγz⟩
  rw [wronskian_spheroidalRadial_three_four_eq_mul hmn hγ hγ2 ⟨hz, hγz⟩] at h
  have hq : z ^ 2 - 1 ≠ 0 := by
    intro he
    apply slitPlane_ne_zero hz'
    rw [zpow_neg, zpow_ofNat, sub_eq_zero.mp he]
    norm_num
  have hI := I_ne_zero
  have hh : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hI
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hq) hh)
  calc
    _ = 2 * I / γ := by linear_combination h
    _ = _ := by field_simp [hγ, hq]

/-! ### §30.11(v) Connection with `𝑃s` and `𝑄s` -/

/-- **Connection with `𝑃s`** (DLMF 30.11.8, with `K^m_n(γ)` from 30.11.10–30.11.11):
`S^{m(1)}_n(z, γ) = K^m_n(γ) 𝑃s^m_n(z, γ²)` for `z ∈ ℂ ∖ (-∞, 1]`, `γ ≠ 0`, `γ²` real. -/
@[dlmf 30.11.E8, dlmf 30.11.E10, dlmf 30.11.E11]
theorem spheroidalRadial_one_eq {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (hγ2 : (γ ^ 2).im = 0) (hz : z ∈ spheroidalCutPlane) :
    spheroidalRadial 1 n m z γ = spheroidalK n m γ * spheroidalPsC n m z (γ ^ 2).re := by
  let γ2 := (γ ^ 2).re
  let A : ℂ := spheroidalANeg n m γ2
  let G := spheroidalPsFactor n m γ2
  let F := spheroidalFourierMoment γ m G 0
  let C := I ^ (m + n) / 2 * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial)
  let p := (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)
  have hA : A ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn γ2)
  have hF : C * F z = (-1 : ℂ) ^ m * spheroidalK n m γ * A * G z :=
    spheroidalFourierMoment_scaled_eq hmn hγ2 z
  have hInt : F z = ∫ x in (-1 : ℝ)..1, exp (-(I * γ * z * x)) *
      (((1 - x ^ 2) ^ ((m : ℝ) / 2) * spheroidalPs n m x γ2 : ℝ) : ℂ) := by
    change spheroidalFourierMoment γ m G 0 z = _
    rw [spheroidalFourierMoment]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
    have hx0 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hG : (((G x).re : ℝ) : ℂ) = G x :=
      Complex.ext (by simp) (by simp [(spheroidalPsFactor_spec hmn γ2).real x, G])
    change (((1 - x ^ 2) ^ m : ℝ) : ℂ) * G x * (-(I * γ * (x : ℂ))) ^ 0 *
      exp (z * -(I * γ * x)) = _
    rw [spheroidalPs, ← mul_assoc, ← Real.rpow_add hx0, add_halves, Real.rpow_natCast,
      ofReal_mul, hG, pow_zero, mul_one, show z * -(I * γ * (x : ℂ)) = -(I * γ * z * x) by ring]
    ring
  have hPC : spheroidalPsC n m z γ2 = (-1 : ℂ) ^ m * (z ^ m * p) * G z := by
    simp only [spheroidalPsC]
    rw [mul_assoc ((-1 : ℂ) ^ m), spheroidalRadialPrefactor_eq m hz]
  apply mul_left_cancel₀ hA
  rw [spheroidalRadial_one_integral hmn hγ hγ2 hz, ← hInt, hPC]
  calc
    _ = (z ^ m * p) * (C * F z) := by dsimp [C, p]; ring
    _ = _ := by
      rw [hF]
      ring

/-- **Connection with `𝑄s`** (DLMF 30.11.9):
`S^{m(2)}_n(z, γ) = (n-m)!/(n+m)! (-1)^{m+1} 𝑄s^m_n(z, γ²)/(γ K^m_n(γ) A^m_n(γ²) A^{-m}_n(γ²))`
for `z ∈ ℂ ∖ (-∞, 1]` with `|z| > 1` and `γz` off `(-∞, 0]`. -/
@[dlmf 30.11.E9]
theorem spheroidalRadial_two_eq {n m : ℕ} (hmn : m ≤ n) {z γ : ℂ} (hγ : γ ≠ 0)
    (hγ2 : (γ ^ 2).im = 0)
    (hf : spheroidalFwd n m (γ ^ 2).re ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0)
    (hz : z ∈ spheroidalCutPlane) (hz1 : 1 < ‖z‖) (hγz : γ * z ∈ slitPlane) :
    spheroidalRadial 2 n m z γ = ((n - m).factorial : ℂ) / (n + m).factorial *
      ((-1) ^ (m + 1) * spheroidalQsC n m z (γ ^ 2).re) /
        (γ * spheroidalK n m γ * spheroidalA n m (γ ^ 2).re * spheroidalANeg n m (γ ^ 2).re) := by
  sorry

end DLMF.Spheroidal
