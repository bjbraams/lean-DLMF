/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Energy.Basic
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Coulomb.Basic.Functions
public import DLMF.Confluent.Basic.Whittaker
import DLMF.Coulomb.Energy.RegularSolution
import DLMF.Coulomb.Irregular
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.Coulomb.KummerRepresentation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Coulomb.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.Confluent.BasicProperties.Conjugation

/-!
# The Kummer form and differential equation of the Coulomb function `f`

The parameter `κ`, the Kummer form of `f`, its differential equation and turning point
(DLMF 33.14.1–33.14.7).

## Main results

* `conj_coulombEnergyFKummer`, `ofReal_coulombEnergyF`: `f` is real; `(f : ℂ)` is the Kummer
  expression 33.14.5.
* `coulombEnergyF_eq_whittakerM`: 33.14.4.
* `analyticAt_coulombEnergyF`: `f` is analytic in `r` and in `ε`, including `ε = 0` (§33.14(ii)).
* `coulombEnergyHKappa_I_mul_neg_eq_coulombG`, `coulombEnergyHKappa_I_mul_eq_coulombG`: for
  `ε > 0` the bracketed form 33.14.7 is a real multiple of `G_ℓ`.
* `ofReal_coulombEnergyH`: the Whittaker form 33.14.7 of `h` away from its removable points.
* `coulombEnergyHKappa_neg`: the sign of `κ` is immaterial in 33.14.7.
* `turningPointR_spec`: `r_tp` is a zero of `ε + 2/r - ℓ(ℓ+1)/r²`.
* `coulomb_potential_substitution`: the substitution 33.14.2 maps 33.2.1 to 33.14.1.

-/

public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Nat Topology ComplexConjugate

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.OrthogonalPolynomials

/-! ### `κ` and the Kummer form of `f` -/

/-- The conjugate of `κ` is `κ` (for `ε ≤ 0`) or `-κ` (for `ε > 0`). -/
theorem conj_coulombKappa (ε r : ℝ) :
    conj (coulombKappa ε r) = coulombKappa ε r ∨ conj (coulombKappa ε r) = -coulombKappa ε r := by
  unfold coulombKappa
  split_ifs
  · exact Or.inl (Complex.conj_ofReal _)
  · exact Or.inl (Complex.conj_ofReal _)
  · right
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Complex conjugation of the Kummer form 33.14.5. -/
theorem conj_coulombEnergyFKummer (κ : ℂ) (ℓ : ℕ) (r : ℝ) :
    conj (coulombEnergyFKummer κ ℓ r) = coulombEnergyFKummer (conj κ) ℓ r := by
  unfold coulombEnergyFKummer
  rw [map_div₀, map_mul, map_mul, map_pow, ← Complex.exp_conj, conj_kummerM]
  simp [map_div₀, map_neg, map_sub, map_add, map_mul, Complex.conj_ofReal, map_natCast,
    map_ofNat]

/-- The Kummer expression 33.14.5 at `κ` of 33.14.6 is real. -/
theorem conj_coulombEnergyFKummer_kappa (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    conj (coulombEnergyFKummer (coulombKappa ε r) ℓ r) =
        coulombEnergyFKummer (coulombKappa ε r) ℓ r := by
  rw [conj_coulombEnergyFKummer]
  rcases conj_coulombKappa ε r with h | h <;> rw [h]
  exact coulombEnergyFKummer_neg _ ℓ r

/-- **`f(ε,ℓ;r)` is real and equals the Kummer form 33.14.5** for `ε ≠ 0`,
`f = (2r)^{ℓ+1} e^{-r/κ} M(ℓ+1-κ,2ℓ+2,2r/κ)/(2ℓ+1)!` (DLMF 33.14.5, §33.14(ii)). -/
@[dlmf 33.14.E5]
theorem ofReal_coulombEnergyF {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (r : ℝ) :
    (coulombEnergyF ε ℓ r : ℂ) = coulombEnergyFKummer (coulombKappa ε r) ℓ r := by
  simp only [coulombEnergyF, hε, ↓reduceIte]
  exact Complex.conj_eq_iff_re.mp (conj_coulombEnergyFKummer_kappa ε ℓ r)

/-- **DLMF 33.14.4**: `f(ε,ℓ;r) = κ^{ℓ+1} M_{κ,ℓ+1/2}(2r/κ)/(2ℓ+1)!` for `ε ≠ 0`. -/
@[dlmf 33.14.E4]
theorem coulombEnergyF_eq_whittakerM {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (r : ℝ) :
    (coulombEnergyF ε ℓ r : ℂ) = coulombKappa ε r ^ (ℓ + 1) *
      whittakerM (coulombKappa ε r) (ℓ + 1 / 2) (2 * r / coulombKappa ε r) / (2 * ℓ + 1)! := by
  rw [ofReal_coulombEnergyF hε, coulombEnergyFKummer, whittakerM]
  have hk := coulombKappa_ne_zero hε r
  set κ := coulombKappa ε r
  rw [show (ℓ : ℂ) + 1 / 2 + 1 / 2 = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show (ℓ : ℂ) + 1 / 2 - κ + 1 / 2 = ℓ + 1 - κ by ring,
    show 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 by ring,
    show -(2 * (r : ℂ) / κ) / 2 = -(r : ℂ) / κ by ring]
  rw [div_pow]
  field_simp

/-- The coefficients `α_k` of 33.19.1 for complex `ε`. -/
private def coulombAlphaC (ε : ℂ) (ℓ : ℕ) : ℕ → ℂ
  | 0 => 2 ^ (ℓ + 1) / (2 * ℓ + 1)!
  | 1 => -(2 ^ (ℓ + 1) / (2 * ℓ + 1)!) / (ℓ + 1)
  | k + 2 => -(2 * coulombAlphaC ε ℓ (k + 1) + ε * coulombAlphaC ε ℓ k) /
      (((k : ℂ) + 2) * ((k : ℂ) + 2 + 2 * ℓ + 1))

/-- At real `ε` the complex coefficients are the real ones. -/
private lemma coulombAlphaC_ofReal (ε : ℝ) (ℓ : ℕ) (k : ℕ) :
    coulombAlphaC ε ℓ k = coulombAlpha ε ℓ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [coulombAlphaC, coulombAlpha]
    | 1, _ => simp [coulombAlphaC, coulombAlpha]
    | k + 2, ih =>
      rw [coulombAlphaC, coulombAlpha, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

/-- Each coefficient `α_k` is a polynomial, hence entire, in `ε`. -/
private lemma differentiable_coulombAlphaC (ℓ : ℕ) (k : ℕ) :
    Differentiable ℂ (fun ε => coulombAlphaC ε ℓ k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp only [coulombAlphaC]; exact differentiable_const _
    | 1, _ => simp only [coulombAlphaC]; exact differentiable_const _
    | k + 2, ih =>
      simp only [coulombAlphaC]
      exact (((ih (k + 1) (by omega)).const_mul 2).add
        (differentiable_id.mul (ih k (by omega)))).neg.div_const _

/-- The bound `|α_k(ε)| ≤ α₀ (2+R)^k / k!` for `|ε| ≤ R`. -/
private lemma norm_coulombAlphaC_le (ℓ : ℕ) {R : ℝ} (hR : 0 ≤ R) {ε : ℂ} (hε : ‖ε‖ ≤ R) (k : ℕ) :
    ‖coulombAlphaC ε ℓ k‖ ≤ 2 ^ (ℓ + 1) / (2 * ℓ + 1)! * (2 + R) ^ k / k ! := by
  set A : ℝ := 2 ^ (ℓ + 1) / (2 * ℓ + 1)!
  set B : ℝ := 2 + R
  have hA : 0 ≤ A := by positivity
  have hB : 2 ≤ B := by simp only [B]; linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      simp only [coulombAlphaC, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      rw [norm_div, norm_pow]; simp [A]
    | 1, _ =>
      simp only [coulombAlphaC, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [norm_div, norm_neg, norm_div, norm_pow]
      have h1 : ‖((ℓ : ℂ) + 1)‖ = ℓ + 1 := by
        rw [show ((ℓ : ℂ) + 1) = ((ℓ + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [h1]
      simp only [norm_ofNat, Complex.norm_natCast]
      have : (1 : ℝ) ≤ ℓ + 1 := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
      calc 2 ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) / (ℓ + 1) ≤ A := by
            simp only [A]; exact div_le_self hA this
        _ ≤ A * B := le_mul_of_one_le_right hA (by linarith)
    | k + 2, ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [coulombAlphaC]
      have hc : ‖((k : ℂ) + 2) * ((k : ℂ) + 2 + 2 * ℓ + 1)‖ = ((k : ℝ) + 2) * (k + 2 * ℓ + 3) := by
        rw [show ((k : ℂ) + 2) * ((k : ℂ) + 2 + 2 * ℓ + 1) =
          ((((k : ℝ) + 2) * (k + 2 * ℓ + 3) : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [norm_div, norm_neg, hc]
      have hpos : 0 < ((k : ℝ) + 2) * (k + 2 * ℓ + 3) := by positivity
      rw [div_le_iff₀ hpos]
      calc ‖2 * coulombAlphaC ε ℓ (k + 1) + ε * coulombAlphaC ε ℓ k‖
          ≤ 2 * ‖coulombAlphaC ε ℓ (k + 1)‖ + R * ‖coulombAlphaC ε ℓ k‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_ofNat]
            gcongr
        _ ≤ 2 * (A * B ^ (k + 1) / (k + 1)!) + R * (A * B ^ k / k !) := by gcongr
        _ ≤ A * B ^ (k + 2) / (k + 2)! * (((k : ℝ) + 2) * (k + 2 * ℓ + 3)) := by
            rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
            push_cast
            have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
            have hBk : 0 ≤ B ^ k := by positivity
            have hk1 : (0 : ℝ) < (k + 1) * k ! := by positivity
            have eL : 2 * (A * B ^ (k + 1) / ((k + 1) * k !)) + R * (A * B ^ k / k !) =
                A * B ^ k / ((k + 1) * k !) * (2 * B + R * (k + 1)) := by
              field_simp; ring
            have eR : A * B ^ (k + 2) / ((k + 1 + 1) * ((k + 1) * k !)) *
                ((k + 2) * (k + 2 * ℓ + 3)) =
                  A * B ^ k / ((k + 1) * k !) * (B ^ 2 * (k + 2 * ℓ + 3)) := by
              field_simp; ring
            rw [eL, eR]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            simp only [B]
            nlinarith [mul_nonneg hk0 hl, mul_nonneg hR hk0, mul_nonneg hR hl, mul_nonneg hR hR,
              mul_nonneg (mul_nonneg hR hR) hk0, mul_nonneg (mul_nonneg hR hR) hl]

/-- The regular Coulomb solution is uniformly bounded by a constant times `r` on the
positive unit interval for energies of absolute value at most one. -/
theorem exists_abs_coulombEnergyF_le_mul (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |coulombEnergyF ε ℓ r| ≤ C * r := by
  let A : ℝ := 2 ^ (ℓ + 1) / (2 * ℓ + 1)!
  let u : ℕ → ℝ := fun k => A * (3 ^ k / k !)
  have hu : Summable u := (Real.summable_pow_div_factorial 3).mul_left A
  have hu₀ (k : ℕ) : 0 ≤ u k := by dsimp [u, A]; positivity
  refine ⟨∑' k, u k, tsum_nonneg hu₀, ?_⟩
  intro ε hε r hr
  let f : ℕ → ℂ := fun k => (coulombAlpha ε ℓ k : ℂ) * (r : ℂ) ^ (k + ℓ + 1)
  have hnorm (k : ℕ) : ‖f k‖ ≤ r * u k := by
    have he : ‖(ε : ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hε
    have hα := norm_coulombAlphaC_le ℓ (by norm_num) he k
    simp only [coulombAlphaC_ofReal, norm_real, Real.norm_eq_abs] at hα
    have hrpow : r ^ (k + ℓ + 1) ≤ r := by
      rw [pow_succ]
      calc r ^ (k + ℓ) * r ≤ 1 * r :=
             mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1 hr.2) hr.1
        _ = r := one_mul r
    simp only [f, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc |coulombAlpha ε ℓ k| * r ^ (k + ℓ + 1) ≤
        (2 ^ (ℓ + 1) / (2 * ℓ + 1)! * (2 + 1 : ℝ) ^ k / k !) * r :=
      mul_le_mul hα hrpow (pow_nonneg hr.1 _) (by positivity)
      _ = r * u k := by dsimp [u, A]; norm_num; ring
  have hs : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm (hu.mul_left r)
  rw [coulombEnergyF_eq_re_coulombfComplex, ← (hasSum_coulombfComplex ε ℓ (r : ℂ)).tsum_eq]
  calc |(∑' k, f k).re| ≤ ‖∑' k, f k‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, r * u k := hs.tsum_le_tsum hnorm (hu.mul_left r)
    _ = _ := by rw [tsum_mul_left, mul_comm]

/-- `f(ε,ℓ;r)` is analytic in `ε ∈ ℝ`, as the real part of a power series in `ε` with
locally uniformly convergent polynomial terms. -/
private lemma analyticAt_coulombEnergyF_eps (ℓ : ℕ) (ε r : ℝ) :
    AnalyticAt ℝ (fun e => coulombEnergyF e ℓ r) ε := by
  set R : ℝ := |ε| + 1
  have hR : 0 ≤ R := by positivity
  set F : ℕ → ℂ → ℂ := fun k e => coulombAlphaC e ℓ k * (r : ℂ) ^ (k + ℓ + 1)
  set u : ℕ → ℝ := fun k => 2 ^ (ℓ + 1) / (2 * ℓ + 1)! * |r| ^ (ℓ + 1) *
    ((2 + R) * |r|) ^ k / (k ! : ℝ)
  have hu : Summable u := by
    have := (Real.summable_pow_div_factorial ((2 + R) * |r|)).mul_left
      (2 ^ (ℓ + 1) / (2 * ℓ + 1)! * |r| ^ (ℓ + 1))
    refine this.congr fun k => ?_
    simp only [u]; ring
  have hle : ∀ k, ∀ e ∈ Metric.ball (0 : ℂ) R, ‖F k e‖ ≤ u k := by
    intro k e he
    rw [Metric.mem_ball, dist_zero_right] at he
    simp only [F, u, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    calc ‖coulombAlphaC e ℓ k‖ * |r| ^ (k + ℓ + 1)
        ≤ 2 ^ (ℓ + 1) / (2 * ℓ + 1)! * (2 + R) ^ k / k ! * |r| ^ (k + ℓ + 1) := by
          gcongr; exact norm_coulombAlphaC_le ℓ hR he.le k
      _ = _ := by rw [mul_pow]; ring
  have hD : DifferentiableOn ℂ (fun e => ∑' k, F k e) (Metric.ball 0 R) :=
    differentiableOn_tsum_of_summable_norm hu
      (fun k => ((differentiable_coulombAlphaC ℓ k).mul_const _).differentiableOn)
      Metric.isOpen_ball hle
  have hmem : (ε : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]; simp only [R]; linarith
  have hA : AnalyticAt ℂ (fun e => ∑' k, F k e) ε :=
    hD.analyticAt (Metric.isOpen_ball.mem_nhds hmem)
  have heq : (fun e : ℝ => coulombEnergyF e ℓ r) = fun e : ℝ => (∑' k, F k (e : ℂ)).re := by
    funext e
    rw [coulombEnergyF_eq_re_coulombfComplex, ← (hasSum_coulombfComplex e ℓ r).tsum_eq]
    simp only [F, coulombAlphaC_ofReal]
  rw [heq]
  exact (reCLM.analyticAt _).comp ((hA.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt ε))

/-- **DLMF §33.14(ii)**: `f(ε,ℓ;r)` is an analytic function of `r ∈ ℝ` and of `ε ∈ ℝ`, including
`ε = 0`. -/
@[dlmf 33.14.ii]
theorem analyticAt_coulombEnergyF (ℓ : ℕ) (ε r : ℝ) :
    AnalyticAt ℝ (fun x => coulombEnergyF ε ℓ x) r ∧
        AnalyticAt ℝ (fun e => coulombEnergyF e ℓ r) ε := by
  refine ⟨?_, analyticAt_coulombEnergyF_eps ℓ ε r⟩
  have heq : (fun x : ℝ => coulombEnergyF ε ℓ x) = fun x : ℝ => (coulombfComplex ε ℓ x).re :=
    funext (coulombEnergyF_eq_re_coulombfComplex ε ℓ)
  rw [heq]
  exact (reCLM.analyticAt _).comp
    ((((differentiable_coulombfComplex ε ℓ).analyticAt (r : ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (ofRealCLM.analyticAt r))

/-! ### The differential equation and the turning point -/

/-- **The Coulomb wave equation in `r`, `ε`** (DLMF 33.14.1): `f(ε,ℓ;r)` satisfies
`w'' + (ε + 2/r - ℓ(ℓ+1)/r²) w = 0` at every `r ≠ 0`. -/
@[dlmf 33.14.E1]
theorem coulombEnergyF_ode (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (coulombEnergyF ε ℓ) (deriv (coulombEnergyF ε ℓ) r) r ∧
      HasDerivAt (deriv (coulombEnergyF ε ℓ))
        (-(ε + 2 / r - ℓ * (ℓ + 1) / r ^ 2) * coulombEnergyF ε ℓ r) r := by
  have hf : coulombEnergyF ε ℓ = fun x : ℝ => (coulombfComplex ε ℓ x).re :=
    funext (coulombEnergyF_eq_re_coulombfComplex ε ℓ)
  have hd : ∀ x : ℝ, HasDerivAt (coulombEnergyF ε ℓ) (deriv (coulombfComplex ε ℓ) x).re x := by
    intro x
    rw [hf]
    exact ((differentiable_coulombfComplex ε ℓ x).hasDerivAt).real_of_complex
  have hd' : deriv (coulombEnergyF ε ℓ) = fun x : ℝ => (deriv (coulombfComplex ε ℓ) x).re :=
    funext fun x => (hd x).deriv
  refine ⟨(hd r).deriv ▸ hd r, ?_⟩
  rw [hd']
  have h := (hasDerivAt_deriv_coulombfComplex ε ℓ (z := (r : ℂ))
      (by exact_mod_cast hr)).real_of_complex
  convert h using 1
  rw [coulombEnergyF_eq_re_coulombfComplex, ← Complex.re_ofReal_mul]
  push_cast
  rfl

/-- **The Coulomb wave equation in `r`, `ε`** (DLMF 33.14.1) for `h(ε,ℓ;r)`, at every `r ≠ 0`. -/
@[dlmf 33.14.E1]
theorem coulombEnergyH_ode (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (coulombEnergyH ε ℓ) (deriv (coulombEnergyH ε ℓ) r) r ∧
      HasDerivAt (deriv (coulombEnergyH ε ℓ))
        (-(ε + 2 / r - ℓ * (ℓ + 1) / r ^ 2) * coulombEnergyH ε ℓ r) r := by
  sorry

/-- **The substitution 33.14.2** `r = -ηρ`, `ε = 1/η²` turns the coefficient of 33.2.1 into that
of 33.14.1: `ε + 2/r - ℓ(ℓ+1)/r² = η^{-2} (1 - 2η/ρ - ℓ(ℓ+1)/ρ²)`, while
`d²/dr² = η^{-2} d²/dρ²` (DLMF 33.14.2). -/
@[dlmf 33.14.E2]
theorem coulomb_potential_substitution {η ρ : ℝ} (hη : η ≠ 0) (hρ : ρ ≠ 0) (ℓ : ℕ) :
    1 / η ^ 2 + 2 / (-η * ρ) - ℓ * (ℓ + 1) / (-η * ρ) ^ 2 =
      1 / η ^ 2 * (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) := by
  field_simp
  ring

/-- **The outer turning point** (DLMF 33.14.3): for `ε > 0`, `r_tp(ε,ℓ)` is a root of
`εr² + 2r - ℓ(ℓ+1) = 0`, so (for `ℓ ≥ 1`, when `r_tp > 0`) a zero of the coefficient
`ε + 2/r - ℓ(ℓ+1)/r²` of 33.14.1. -/
@[dlmf 33.14.E3]
theorem turningPointR_spec {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ε * turningPointR ε ℓ ^ 2 + 2 * turningPointR ε ℓ - ℓ * (ℓ + 1) = 0 := by
  unfold turningPointR
  have h0 : 0 ≤ 1 + ε * (ℓ * (ℓ + 1)) := by positivity
  have hs := Real.sq_sqrt h0
  set s := Real.sqrt (1 + ε * (ℓ * (ℓ + 1)))
  have key : ε * ((s - 1) / ε) ^ 2 + 2 * ((s - 1) / ε) = (s ^ 2 - 1) / ε := by
    field_simp; ring
  rw [key, hs]
  field_simp
  ring

/-- The turning point is positive for `ℓ ≥ 1`. -/
@[dlmf 33.14.E3]
theorem turningPointR_pos {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < turningPointR ε ℓ := by
  unfold turningPointR
  apply div_pos _ hε
  have : (1 : ℝ) < 1 + ε * (ℓ * (ℓ + 1)) := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have : 0 < ε * (ℓ * (ℓ + 1)) := by positivity
    linarith
  have := Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 1 + ε * (ℓ * (ℓ + 1)) by simpa using this)
  linarith

/-- The power series 33.19.1 of `f(ε,ℓ;r)` in real form. -/
private lemma hasSum_coulombAlpha_mul_pow (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    HasSum (fun k => coulombAlpha ε ℓ k * r ^ (k + ℓ + 1)) (coulombEnergyF ε ℓ r) := by
  have h := Complex.hasSum_re (hasSum_coulombfComplex ε ℓ r)
  rw [← coulombEnergyF_eq_re_coulombfComplex] at h
  convert h using 1
  funext k
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **DLMF §33.14(i)** for `f`: `f(ε,ℓ;r) ~ (2r)^{ℓ+1}/(2ℓ+1)!` as `r → 0`. -/
theorem coulombEnergyF_isEquivalent_zero (ε : ℝ) (ℓ : ℕ) :
    (fun r => coulombEnergyF ε ℓ r) ~[𝓝[≠] 0] (fun r => (2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)!) := by
  set α := coulombAlpha ε ℓ
  obtain ⟨M, hM⟩ :=
    (hasSum_coulombAlpha_mul_pow ε ℓ 2).summable.tendsto_atTop_zero.norm.bddAbove_range
  have hb : ∀ k (r : ℝ), r ∈ Icc (-1 : ℝ) 1 → ‖α k * r ^ k‖ ≤ M * (1 / 2) ^ k := by
    intro k r hr
    have h1 := hM ⟨k, rfl⟩
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_two] at h1 ⊢
    have hr1 : |r| ≤ 1 := abs_le.2 hr
    have h2 : |α k| * 2 ^ k ≤ M := by
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ k + ℓ + 1)) (abs_nonneg _)
    calc |α k| * |r| ^ k ≤ |α k| :=
          mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr1)
      _ = |α k| * 2 ^ k * (1 / 2) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M * (1 / 2) ^ k := by gcongr
  have hcont : ContinuousOn (fun r : ℝ => ∑' k, α k * r ^ k) (Icc (-1) 1) :=
    continuousOn_tsum (fun k => by fun_prop)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) hb
  have hg0 : ∑' k, α k * (0 : ℝ) ^ k = α 0 := by
    rw [tsum_eq_single 0 fun k hk => by simp [hk]]
    simp
  have hα0 : α 0 = 2 ^ (ℓ + 1) / (2 * ℓ + 1)! := rfl
  have hα0ne : α 0 ≠ 0 := by rw [hα0]; positivity
  refine isEquivalent_of_tendsto_one ?_
  have ht : Tendsto (fun r : ℝ => ∑' k, α k * r ^ k) (𝓝[≠] 0) (𝓝 (α 0)) := by
    rw [← hg0]
    exact ((hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto).mono_left
      nhdsWithin_le_nhds
  have h1 := ht.div_const (α 0)
  rw [div_self hα0ne] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  rw [Pi.div_apply, ← (hasSum_coulombAlpha_mul_pow ε ℓ r).tsum_eq]
  rw [show (fun k => coulombAlpha ε ℓ k * r ^ (k + ℓ + 1)) =
    fun k => r ^ (ℓ + 1) * (α k * r ^ k) from funext fun k => by ring]
  rw [tsum_mul_left, hα0, mul_pow]
  have : r ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hr
  field_simp

/-- **The regular singularity at `r = 0`** (DLMF §33.14(i)): the indices are `ℓ+1` and `-ℓ`;
`f(ε,ℓ;r) ~ (2r)^{ℓ+1}/(2ℓ+1)!` and `h(ε,ℓ;r) ~ (2ℓ)!/(π (2r)^ℓ)` as `r → 0`. -/
@[dlmf 33.14.i]
theorem coulombEnergyF_coulombEnergyH_isEquivalent_zero (ε : ℝ) (ℓ : ℕ) :
    (fun r => coulombEnergyF ε ℓ r) ~[𝓝[≠] 0] (fun r => (2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)!) ∧
      (fun r => coulombEnergyH ε ℓ r) ~[𝓝[≠] 0] (fun r => (2 * ℓ)! / (π * (2 * r) ^ ℓ)) := by
  exact ⟨coulombEnergyF_isEquivalent_zero ε ℓ, sorry⟩

/-! ### The irregular solution -/

/-- The bracketed form 33.14.7 at `κ = -iη`, `r = -ηρ` (`η ≠ 0`, `ρ > 0`) in terms of
`H^+_ℓ(η,ρ)` and the (real) Coulomb wave. -/
theorem coulombEnergyHKappa_I_mul_neg_eq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    coulombEnergyHKappa (I * (-η : ℝ)) S ℓ (-η * ρ) =
      (((-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) : ℝ) : ℂ) *
        coulombHPlus ℓ η ρ -
      I * ((S * (‖Gamma (ℓ + 1 + I * η)‖ ^ 2 * (-1) ^ ℓ * 2 ^ ℓ * (coulombWave ℓ η ρ).re /
        ((2 * ℓ + 1)! * π * η ^ ℓ)) : ℝ) : ℂ) := by
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hz : 2 * (((-η * ρ : ℝ)) : ℂ) / (I * ((-η : ℝ) : ℂ)) = -2 * I * ρ := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have ha : (ℓ : ℂ) + 1 - I * ((-η : ℝ) : ℂ) = ℓ + 1 + I * η := by push_cast; ring
  have hb : (ℓ : ℂ) + 1 + I * ((-η : ℝ) : ℂ) = conj ((ℓ : ℂ) + 1 + I * η) := by
    simp
  have he : exp (-(-2 * I * ρ) / 2) = exp (I * ρ) := by congr 1; ring
  unfold coulombEnergyHKappa
  rw [hz, ha, hb, Gamma_conj, he]
  set g := Gamma ((ℓ : ℂ) + 1 + I * η) with hg
  have hw := coulombWave_eq_conj_form ℓ η ρ
  have hwr : coulombWave ℓ η ρ = ((coulombWave ℓ η ρ).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (conj_coulombWave ℓ η ρ)).symm
  rw [show -(2 * I * (ρ : ℂ)) = -2 * I * ρ by ring] at hw
  have hH := coulombHPlus_eq ℓ η hρ
  rw [hH, coulombAPlus, show coulombSigma ℓ η = arg g from rfl]
  set U := kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ)
  set M := kummerM ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ)
  set w := (coulombWave ℓ η ρ).re
  have hgN : g = (‖g‖ : ℂ) * exp (arg g * I) := (norm_mul_exp_arg_mul_I g).symm
  have hgc : g * conj g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have hM : exp (I * ρ) * (-2 * I * ρ) ^ (ℓ + 1) * M = (-2 * I) ^ (ℓ + 1) * (w : ℂ) := by
    rw [← hwr, hw, mul_pow]; ring
  rw [hM]
  set N := ‖g‖
  set e := exp (arg g * I)
  have hN : (N : ℂ) ≠ 0 := by
    have : g ≠ 0 := Gamma_nat_add_one_add_I_mul_ne_zero ℓ η
    exact_mod_cast norm_ne_zero_iff.mpr this
  have he0 : e ≠ 0 := exp_ne_zero _
  have hcg : conj g = (N : ℂ) ^ 2 / g := by
    rw [eq_div_iff (by rw [hgN]; exact mul_ne_zero hN he0), mul_comm, hgc]; push_cast; ring
  have hI : (-2 * I) ^ (ℓ + 1) = (-2) ^ ℓ * (-2) * I ^ ℓ * I := by
    rw [mul_pow, pow_succ, pow_succ]; ring
  have hIe : (I * ((-η : ℝ) : ℂ)) ^ ℓ = I ^ ℓ * ((-1) ^ ℓ * (η : ℂ) ^ ℓ) := by
    push_cast; rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
  have hIl : I ^ ℓ ≠ 0 := pow_ne_zero _ I_ne_zero
  have hm1 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hm2 : ((-2 : ℂ) ^ ℓ) = (-1) ^ ℓ * 2 ^ ℓ := by rw [← mul_pow]; norm_num
  have hexp : (Real.exp (-π * η / 2) : ℂ) * (Real.exp (π * η / 2) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]; ring_nf; simp
  have hexp' : ∀ x : ℝ, ((x : ℝ) : ℂ) = (x : ℂ) := fun _ => rfl
  have key : g / (π * (I * ((-η : ℝ) : ℂ)) ^ ℓ) * (exp (I * ρ) * (-2 * I * ρ) ^ (ℓ + 1) * U +
      (-1) ^ ℓ * S * conj g / (2 * (2 * ℓ + 1)!) * ((-2 * I) ^ (ℓ + 1) * (w : ℂ))) =
      (((-1) ^ ℓ * N * Real.exp (-π * η / 2) / (π * η ^ ℓ) : ℝ) : ℂ) *
        (e * (Real.exp (π * η / 2) : ℂ) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * (-I) *
          (ρ : ℂ) ^ (ℓ + 1) * exp (I * ρ) * U) +
      I * ((-(N ^ 2 * (-1) ^ ℓ * S * 2 ^ ℓ * w / ((2 * ℓ + 1)! * π * η ^ ℓ)) : ℝ) : ℂ) := by
    rw [hcg, hIe, hI, mul_pow, hI, hm2]
    conv_lhs => rw [hgN]
    rw [ofReal_div, ofReal_mul, ofReal_mul, hexp']
    generalize Real.exp (-π * η / 2) = q at *
    generalize (Real.exp (π * η / 2) : ℂ) = q' at *
    push_cast
    field_simp
    linear_combination (exp (I * ρ) * ρ * (ρ : ℂ) ^ ℓ * U * 2 ^ ℓ * 2 * e) *
      ((-1) ^ (ℓ * 2) * hexp + hm1)
  rw [key]
  push_cast
  ring

/-- The bracketed form 33.14.7 at `κ = iη`, `r = -ηρ` (`η ≠ 0`, `ρ > 0`) in terms of
`H^-_ℓ(η,ρ)` and the (real) Coulomb wave. -/
theorem coulombEnergyHKappa_I_mul_eq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    coulombEnergyHKappa (I * (η : ℝ)) S ℓ (-η * ρ) =
      (((-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) : ℝ) : ℂ) *
        coulombHMinus ℓ η ρ +
      I * ((S * (‖Gamma (ℓ + 1 + I * η)‖ ^ 2 * (-1) ^ ℓ * 2 ^ ℓ * (coulombWave ℓ η ρ).re /
        ((2 * ℓ + 1)! * π * η ^ ℓ)) : ℝ) : ℂ) := by
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hz : 2 * (((-η * ρ : ℝ)) : ℂ) / (I * (η : ℂ)) = 2 * I * ρ := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have ha : (ℓ : ℂ) + 1 - I * (η : ℂ) = conj ((ℓ : ℂ) + 1 + I * η) := by
    simp; ring
  have he : exp (-(2 * I * ρ) / 2) = exp (-I * ρ) := by congr 1; ring
  unfold coulombEnergyHKappa
  rw [hz, he]
  have hU : kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) =
    kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) := rfl
  rw [ha, Gamma_conj]
  rw [← ha]
  set g := Gamma ((ℓ : ℂ) + 1 + I * η) with hg
  have hw : coulombWave ℓ η ρ = (ρ : ℂ) ^ (ℓ + 1) * exp (-I * ρ) *
      kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) := rfl
  have hwr : coulombWave ℓ η ρ = ((coulombWave ℓ η ρ).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (conj_coulombWave ℓ η ρ)).symm
  rw [coulombHMinus_eq ℓ η hρ, coulombAPlus, show coulombSigma ℓ η = arg g from rfl]
  set U := kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)
  set M := kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)
  set w := (coulombWave ℓ η ρ).re
  have hgN : g = (‖g‖ : ℂ) * exp (arg g * I) := (norm_mul_exp_arg_mul_I g).symm
  have hgc : g * conj g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have hM : exp (-I * ρ) * (2 * I * ρ) ^ (ℓ + 1) * M = (2 * I) ^ (ℓ + 1) * (w : ℂ) := by
    rw [← hwr, hw, mul_pow]; ring
  rw [hM]
  set N := ‖g‖
  set e := exp (arg g * I)
  have hN : (N : ℂ) ≠ 0 := by
    have : g ≠ 0 := Gamma_nat_add_one_add_I_mul_ne_zero ℓ η
    exact_mod_cast norm_ne_zero_iff.mpr this
  have he0 : e ≠ 0 := exp_ne_zero _
  have hce : conj e = e⁻¹ := by
    simp only [e, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_neg]; ring_nf
  have hcg : conj g = (N : ℂ) * e⁻¹ := by
    rw [hgN, map_mul, conj_ofReal, hce]
  have hI : (2 * I) ^ (ℓ + 1) = 2 ^ ℓ * 2 * I ^ ℓ * I := by
    rw [mul_pow, pow_succ, pow_succ]; ring
  have hIe : (I * (η : ℂ)) ^ ℓ = I ^ ℓ * (η : ℂ) ^ ℓ := by rw [mul_pow]
  have hIl : I ^ ℓ ≠ 0 := pow_ne_zero _ I_ne_zero
  have hm1 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hexp : (Real.exp (-π * η / 2) : ℂ) * (Real.exp (π * η / 2) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]; ring_nf; simp
  have hexp' : ∀ x : ℝ, ((x : ℝ) : ℂ) = (x : ℂ) := fun _ => rfl
  have hcA : conj (e * (Real.exp (π * η / 2) : ℂ) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * (-I)) =
      e⁻¹ * (Real.exp (π * η / 2) : ℂ) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * I := by
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, conj_ofReal, conj_I, hce, neg_neg]
  rw [hcA]
  have key : conj g / (π * (I * (η : ℂ)) ^ ℓ) * (exp (-I * ρ) * (2 * I * ρ) ^ (ℓ + 1) * U +
      (-1) ^ ℓ * S * g / (2 * (2 * ℓ + 1)!) * ((2 * I) ^ (ℓ + 1) * (w : ℂ))) =
      (((-1) ^ ℓ * N * Real.exp (-π * η / 2) / (π * η ^ ℓ) : ℝ) : ℂ) *
        (e⁻¹ * (Real.exp (π * η / 2) : ℂ) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * I *
          (ρ : ℂ) ^ (ℓ + 1) * exp (-I * ρ) * U) +
      I * ((N ^ 2 * (-1) ^ ℓ * S * 2 ^ ℓ * w / ((2 * ℓ + 1)! * π * η ^ ℓ) : ℝ) : ℂ) := by
    rw [hcg, hIe, mul_pow, hI]
    conv_lhs => rw [hgN]
    rw [ofReal_div, ofReal_mul, ofReal_mul, hexp']
    generalize Real.exp (-π * η / 2) = q at *
    generalize (Real.exp (π * η / 2) : ℂ) = q' at *
    push_cast
    field_simp
    linear_combination (-(exp (-(I * ρ)) * ρ * (ρ : ℂ) ^ ℓ * U * 2 ^ ℓ * 2)) *
      ((-1) ^ (ℓ * 2) * hexp + hm1)
  rw [key]
  push_cast
  ring

/-- The two coefficients of `coulombEnergyHKappa_I_mul_neg_eq` are linked through `F_ℓ`. -/
private lemma coulombEnergyHKappa_coeff_mul_coulombF (ℓ : ℕ) (η ρ : ℝ) :
    (-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) * coulombF ℓ η ρ =
      Real.exp (-π * η) * (‖Gamma (ℓ + 1 + I * η)‖ ^ 2 * (-1) ^ ℓ * 2 ^ ℓ *
        (coulombWave ℓ η ρ).re / ((2 * ℓ + 1)! * π * η ^ ℓ)) := by
  have hF : coulombF ℓ η ρ = coulombC ℓ η * (coulombWave ℓ η ρ).re := by
    rw [coulombF, re_ofReal_mul]
  have he : Real.exp (-π * η) = Real.exp (-π * η / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hF, coulombC, he]
  ring

/-- For `ρ > 0`, `η ≠ 0`, the bracketed form 33.14.7 at `κ = -iη`, `r = -ηρ` and
`S = e^{-πη}` is a real multiple of `G_ℓ(η,ρ)`. -/
theorem coulombEnergyHKappa_I_mul_neg_eq_coulombG (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    coulombEnergyHKappa (I * (-η : ℝ)) (Real.exp (-π * η)) ℓ (-η * ρ) =
      (((-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) *
        coulombG ℓ η ρ : ℝ) : ℂ) := by
  rw [coulombEnergyHKappa_I_mul_neg_eq ℓ hη hρ, (coulombH_eq_G_add_I_mul_F ℓ η hρ).1,
    ← coulombEnergyHKappa_coeff_mul_coulombF]
  push_cast
  ring

/-- For `ρ > 0`, `η ≠ 0`, the bracketed form 33.14.7 at `κ = iη`, `r = -ηρ` and
`S = e^{-πη}` is a real multiple of `G_ℓ(η,ρ)`. -/
theorem coulombEnergyHKappa_I_mul_eq_coulombG (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombEnergyHKappa (I * (η : ℝ)) (Real.exp (-π * η)) ℓ (-η * ρ) =
      (((-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) *
        coulombG ℓ η ρ : ℝ) : ℂ) := by
  rw [coulombEnergyHKappa_I_mul_eq ℓ hη hρ, (coulombH_eq_G_add_I_mul_F ℓ η hρ).2,
    ← coulombEnergyHKappa_coeff_mul_coulombF]
  push_cast
  ring

/-- For real `k ≠ 0` with `2r/k > 0`, the bracketed form 33.14.7 is real. -/
private lemma conj_coulombEnergyHKappa_ofReal {k S r : ℝ} (ℓ : ℕ) (h : 0 < 2 * r / k) :
    conj (coulombEnergyHKappa (k : ℂ) S ℓ r) = coulombEnergyHKappa (k : ℂ) S ℓ r := by
  have hz : (2 * (r : ℂ) / (k : ℂ)) = ((2 * r / k : ℝ) : ℂ) := by push_cast; ring
  have hs : ((2 * r / k : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr h
  unfold coulombEnergyHKappa
  rw [hz]
  simp only [map_mul, map_div₀, map_add, map_pow, map_neg, map_sub, ← exp_conj,
    conj_kummerU _ _ hs, conj_kummerM, ← Gamma_conj, conj_ofReal, map_natCast, map_one,
    map_ofNat]

/-- The Whittaker form of 33.14.7 is `coulombEnergyHFormula`. -/
private lemma whittaker_form_eq_coulombEnergyHFormula (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    Gamma (ℓ + 1 - coulombKappa ε r) / (π * coulombKappa ε r ^ ℓ) *
      (whittakerW (coulombKappa ε r) (ℓ + 1 / 2) (2 * r / coulombKappa ε r) +
        (-1) ^ ℓ * coulombSFactor ε r * Gamma (ℓ + 1 + coulombKappa ε r) / (2 * (2 * ℓ + 1)!) *
          whittakerM (coulombKappa ε r) (ℓ + 1 / 2) (2 * r / coulombKappa ε r)) =
      coulombEnergyHFormula ε ℓ r := by
  unfold coulombEnergyHFormula coulombEnergyHKappa whittakerW whittakerM
  set κ := coulombKappa ε r
  rw [show (1 / 2 : ℂ) + (ℓ + 1 / 2) - κ = ℓ + 1 - κ by ring,
    show (ℓ : ℂ) + 1 / 2 - κ + 1 / 2 = ℓ + 1 - κ by ring,
    show (1 : ℂ) + 2 * (ℓ + 1 / 2) = 2 * ℓ + 2 by ring,
    show (1 / 2 : ℂ) + (ℓ + 1 / 2) = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring,
    show (ℓ : ℂ) + 1 / 2 + 1 / 2 = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]

/-- For `ε > 0`, `κ = i ε^{-1/2}`. -/
private lemma coulombKappa_of_pos {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    coulombKappa ε r = I * ((ε ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  simp only [coulombKappa, not_lt.mpr hε.le, ↓reduceIte]

/-- For `ε > 0` and `r ≠ 0`, the bracketed form 33.14.7 is a real multiple of a value of `G_ℓ`:
both for `κ` and for `-κ`, which gives the same value. -/
private lemma coulombEnergyHKappa_pm_eq {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ∃ x : ℝ, coulombEnergyHKappa (coulombKappa ε r) (coulombSFactor ε r) ℓ r = x ∧
      coulombEnergyHKappa (-coulombKappa ε r) (coulombSFactor ε r) ℓ r = x := by
  set t := ε ^ (-(1 / 2 : ℝ)) with ht
  have htp : 0 < t := Real.rpow_pos_of_pos hε _
  rw [coulombKappa_of_pos hε]
  rcases hr.lt_or_gt with hneg | hpos
  · -- `η = t`, `ρ = -r/t`
    have hS : coulombSFactor ε r = Real.exp (-π * t) := by
      simp only [coulombSFactor, not_lt.mpr hε.le, not_lt.mpr hneg.le, ↓reduceIte]
      congr 1; ring
    have hρ : 0 < -r / t := div_pos (neg_pos.mpr hneg) htp
    have hrr : r = -t * (-r / t) := by field_simp
    rw [hS, hrr]
    refine ⟨_, coulombEnergyHKappa_I_mul_eq_coulombG ℓ htp.ne' hρ, ?_⟩
    rw [show -(I * (t : ℂ)) = I * ((-t : ℝ) : ℂ) by push_cast; ring]
    exact coulombEnergyHKappa_I_mul_neg_eq_coulombG ℓ htp.ne' hρ
  · -- `η = -t`, `ρ = r/t`
    have hS : coulombSFactor ε r = Real.exp (-π * (-t)) := by
      simp only [coulombSFactor, not_lt.mpr hε.le, hpos, ↓reduceIte]
      congr 1; ring
    have hρ : 0 < r / t := div_pos hpos htp
    have hrr : r = -(-t) * (r / t) := by field_simp
    have ht0 : -t ≠ 0 := by linarith
    rw [hS, hrr]
    have h1 := coulombEnergyHKappa_I_mul_neg_eq_coulombG ℓ ht0 hρ
    rw [show ((-(-t) : ℝ) : ℂ) = (t : ℂ) by push_cast; ring] at h1
    exact ⟨_, h1, by
      rw [show -(I * (t : ℂ)) = I * ((-t : ℝ) : ℂ) by push_cast; ring]
      exact coulombEnergyHKappa_I_mul_eq_coulombG ℓ ht0 hρ⟩

/-- **DLMF 33.14.7 (Whittaker form)**: away from `ε = 0` and from the poles of `Γ(ℓ+1-κ)`,
`h(ε,ℓ;r) = Γ(ℓ+1-κ)/(πκ^ℓ) (W_{κ,ℓ+1/2}(2r/κ) + (-1)^ℓ S(ε,r) Γ(ℓ+1+κ)/(2(2ℓ+1)!)
M_{κ,ℓ+1/2}(2r/κ))`, the right-hand side being real (`r ≠ 0`). -/
@[dlmf 33.14.E7]
theorem ofReal_coulombEnergyH {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0)
    (hpole : ∀ m : ℕ, (ℓ : ℂ) + 1 - coulombKappa ε r ≠ -(m : ℂ)) :
    (coulombEnergyH ε ℓ r : ℂ) = Gamma (ℓ + 1 - coulombKappa ε r) / (π * coulombKappa ε r ^ ℓ) *
      (whittakerW (coulombKappa ε r) (ℓ + 1 / 2) (2 * r / coulombKappa ε r) +
        (-1) ^ ℓ * coulombSFactor ε r * Gamma (ℓ + 1 + coulombKappa ε r) / (2 * (2 * ℓ + 1)!) *
          whittakerM (coulombKappa ε r) (ℓ + 1 / 2) (2 * r / coulombKappa ε r)) := by
  rw [whittaker_form_eq_coulombEnergyHFormula]
  have hre : coulombEnergyH ε ℓ r = (coulombEnergyHFormula ε ℓ r).re := by
    unfold coulombEnergyH
    split_ifs with h
    · exfalso
      rcases h with h | ⟨m, hm⟩
      · exact hε h
      · exact hpole m hm
    · rfl
  rw [hre]
  refine Complex.conj_eq_iff_re.mp ?_
  rcases hε.lt_or_gt with hneg | hpos
  · unfold coulombEnergyHFormula
    set t := (-ε) ^ (-(1 / 2 : ℝ))
    have htp : 0 < t := Real.rpow_pos_of_pos (neg_pos.mpr hneg) _
    rcases hr.lt_or_gt with hr' | hr'
    · have hk : coulombKappa ε r = ((-t : ℝ) : ℂ) := by
        simp only [coulombKappa, hneg, not_lt.mpr hr'.le, ↓reduceIte, t]
      rw [hk]
      exact conj_coulombEnergyHKappa_ofReal ℓ (div_pos_of_neg_of_neg (by linarith) (by linarith))
    · have hk : coulombKappa ε r = ((t : ℝ) : ℂ) := by
        simp only [coulombKappa, hneg, hr', ↓reduceIte, t]
      rw [hk]
      exact conj_coulombEnergyHKappa_ofReal ℓ (by positivity)
  · obtain ⟨x, h1, -⟩ := coulombEnergyHKappa_pm_eq hpos ℓ hr
    rw [coulombEnergyHFormula, h1, conj_ofReal]

/-- **The sign of `κ` is immaterial in 33.14.7** (DLMF §33.14(iii)): for `ε > 0` the bracketed
form with `-κ = -iε^{-1/2}` gives the same value. -/
@[dlmf 33.14.iii]
theorem coulombEnergyHKappa_neg {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    coulombEnergyHKappa (-coulombKappa ε r) (coulombSFactor ε r) ℓ r =
      coulombEnergyHKappa (coulombKappa ε r) (coulombSFactor ε r) ℓ r := by
  obtain ⟨x, h1, h2⟩ := coulombEnergyHKappa_pm_eq hε ℓ hr
  rw [h1, h2]

/-- **DLMF §33.14(iii)**: `h(ε,ℓ;r)` is an analytic function of `r` for `r ≠ 0` and of `ε` for
`ε ≠ 0`, and the real part of 33.14.7 tends to `h(ε,ℓ;r)` as `e` decreases to `ε`, so that the
limits in the definition exist (at `ε = 0`, `r > 0` the formula vanishes at the poles
`e = -1/n²` of `Γ(ℓ+1-κ)`, which accumulate at `0`, so the limit is one-sided). -/
@[dlmf 33.14.iii]
theorem analyticAt_coulombEnergyH (ℓ : ℕ) :
    (∀ ε r : ℝ, r ≠ 0 → AnalyticAt ℝ (fun x => coulombEnergyH ε ℓ x) r) ∧
      (∀ ε r : ℝ, ε ≠ 0 → r ≠ 0 → AnalyticAt ℝ (fun e => coulombEnergyH e ℓ r) ε) ∧
      (∀ ε r : ℝ, r ≠ 0 →
        Tendsto (fun e => (coulombEnergyHFormula e ℓ r).re) (𝓝[>] ε)
            (𝓝 (coulombEnergyH ε ℓ r))) := by
  sorry

end DLMF.Coulomb
