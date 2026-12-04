/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Convex.Contractible
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Frobenius series of the spheroidal equation

The Frobenius solution at `z = 1` of the equation of the entire factor of a spheroidal
eigenfunction (DLMF §30.3(i)), and the Wronskian argument showing that an entire solution forces
`Y(0) Y'(0) = 0`.

## Main definitions

* `frobeniusCoeff`, `frobeniusSeries`, `frobeniusSolution`: the Frobenius coefficients, series
  and solution at `z = 1`, with value `1` there.
* `frobeniusMajorant`: a majorant of the Frobenius coefficients.
* `IsFactorSolution`: the factor equation on an open set.
* `odeSeriesCoeff`: the coefficients of `A f'' + B f' + C f` for quadratic `A, B, C`.

## Main results

* `hasFPowerSeriesOnBall_frobeniusSeries`, `frobeniusSolution_isFactorSolution`: the Frobenius
  series converges and solves the factor equation.
* `isFactorSolution_wronskian_frobeniusSolution_zero`: the Wronskian of an entire solution with
  the Frobenius solution.
* `frobeniusSolution_mul_deriv_zero_eq_zero`: entire solutions force `Y(0) Y'(0) = 0`.
-/

public noncomputable section

open Complex Set Filter FormalMultilinearSeries

open scoped Topology ENNReal ContDiff

namespace DLMF.Spheroidal

/-- Shifted Frobenius coefficients at `z = 1`. -/
@[expose]
def frobeniusShiftedCoeff {K : Type*} [Field K] (m : ℕ) (γ2 c : K) : ℕ → K
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | k + 3 => ((c - (k : K) * (k + 2 * m + 1)) * frobeniusShiftedCoeff m γ2 c (k + 2) -
      2 * γ2 * frobeniusShiftedCoeff m γ2 c (k + 1) - γ2 * frobeniusShiftedCoeff m γ2 c k) /
          (2 * ((k : K) + 1) * (k + m + 1))

/-- The coefficients commute with ring homomorphisms. -/
lemma map_frobeniusShiftedCoeff {K L : Type*} [Field K] [Field L] (f : K →+* L) (m : ℕ) (γ2 c : K)
    (k : ℕ) : f (frobeniusShiftedCoeff m γ2 c k) = frobeniusShiftedCoeff m (f γ2) (f c) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [frobeniusShiftedCoeff]
    | 1, _ => simp [frobeniusShiftedCoeff]
    | 2, _ => simp [frobeniusShiftedCoeff]
    | k + 3, ih =>
      simp only [frobeniusShiftedCoeff, map_div₀, map_sub, map_mul, map_add, map_natCast,
          map_ofNat, map_one]
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]

/-- Majorant of the Frobenius coefficients for `‖c‖ ≤ K` and `‖γ2‖ ≤ G`. -/
@[expose]
def frobeniusMajorant (m : ℕ) (G K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | k + 3 => ((K + (k : ℝ) * (k + 2 * m + 1)) * frobeniusMajorant m G K (k + 2) +
      2 * G * frobeniusMajorant m G K (k + 1) + G * frobeniusMajorant m G K k) /
          (2 * ((k : ℝ) + 1) * (k + m + 1))

/-- The majorant is nonnegative. -/
private lemma frobeniusMajorant_nonneg (m : ℕ) {G K : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) (k : ℕ) :
    0 ≤ frobeniusMajorant m G K k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [frobeniusMajorant]
    | 1, _ => simp [frobeniusMajorant]
    | 2, _ => simp [frobeniusMajorant]
    | k + 3, ih =>
      simp only [frobeniusMajorant]
      have := ih (k + 2) (by omega); have := ih (k + 1) (by omega); have := ih k (by omega)
      positivity

/-- The majorant bounds the coefficients for `‖γ2‖ ≤ G` and `‖c‖ ≤ K`. -/
private lemma norm_frobeniusShiftedCoeff_le_majorant (m : ℕ) {γ2 c : ℂ} {G K : ℝ}
    (hγ2 : ‖γ2‖ ≤ G) (hc : ‖c‖ ≤ K) (k : ℕ) :
    ‖frobeniusShiftedCoeff m γ2 c k‖ ≤ frobeniusMajorant m G K k := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hγ2
  have hK : 0 ≤ K := (norm_nonneg _).trans hc
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [frobeniusShiftedCoeff, frobeniusMajorant]
    | 1, _ => simp [frobeniusShiftedCoeff, frobeniusMajorant]
    | 2, _ => simp [frobeniusShiftedCoeff, frobeniusMajorant]
    | k + 3, ih =>
      simp only [frobeniusShiftedCoeff, frobeniusMajorant]
      have h2 := ih (k + 2) (by omega); have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hd : ‖(2 * ((k : ℂ) + 1) * (k + m + 1))‖ = 2 * ((k : ℝ) + 1) * (k + m + 1) := by
        rw [show (2 * ((k : ℂ) + 1) * (k + m + 1)) = ((2 * ((k : ℝ) + 1) * (k + m + 1) : ℝ) : ℂ)
          by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_div, hd]
      gcongr
      have hck : ‖c - (k : ℂ) * (k + 2 * m + 1)‖ ≤ K + (k : ℝ) * (k + 2 * m + 1) := by
        refine (norm_sub_le _ _).trans (add_le_add hc (le_of_eq ?_))
        rw [show (k : ℂ) * (k + 2 * m + 1) = (((k : ℝ) * (k + 2 * m + 1) : ℝ) : ℂ) by
            push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖(c - (k : ℂ) * (k + 2 * m + 1)) * frobeniusShiftedCoeff m γ2 c (k + 2) - 2 * γ2 *
             frobeniusShiftedCoeff m γ2 c (k + 1) -
            γ2 * frobeniusShiftedCoeff m γ2 c k‖
          ≤ ‖c - (k : ℂ) * (k + 2 * m + 1)‖ * ‖frobeniusShiftedCoeff m γ2 c (k + 2)‖ +
            2 * ‖γ2‖ * ‖frobeniusShiftedCoeff m γ2 c (k + 1)‖ + ‖γ2‖ *
                ‖frobeniusShiftedCoeff m γ2 c k‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
            · rw [norm_mul, norm_mul, norm_mul]; norm_num
            · rw [norm_mul]
        _ ≤ _ := by
            have := norm_nonneg (frobeniusShiftedCoeff m γ2 c (k + 2))
            gcongr

/-- Geometric bound `C (3/5)^k` for the majorant. -/
private lemma exists_frobeniusMajorant_le_geometric (m : ℕ) {G K : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ k, frobeniusMajorant m G K k ≤ C * (3 / 5) ^ k := by
  set N : ℕ := ⌈5 * (2 * (m : ℝ) + 1) + 5 * K + 31 * G⌉₊ + 1
  set M : ℝ := ∑ j ∈ Finset.range (N + 3), frobeniusMajorant m G K j / (3 / 5) ^ j
  have hterm : ∀ j < N + 3, frobeniusMajorant m G K j ≤ M * (3 / 5) ^ j := by
    intro j hj
    have h0 : ∀ i ∈ Finset.range (N + 3), 0 ≤ frobeniusMajorant m G K i / (3 / 5) ^ i :=
      fun i _ => div_nonneg (frobeniusMajorant_nonneg m hG hK i) (by positivity)
    have := Finset.single_le_sum h0 (Finset.mem_range.2 hj)
    rw [div_le_iff₀ (by positivity)] at this
    exact this
  refine ⟨M, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < N + 3
    · exact hterm k hk
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
    have hN : 5 * (2 * (m : ℝ) + 1) + 5 * K + 31 * G + 1 ≤ N := by
      have := Nat.le_ceil (5 * (2 * (m : ℝ) + 1) + 5 * K + 31 * G)
      simp only [N]; push_cast; linarith
    have h2 := ih (k + 2) (by omega); have h1 := ih (k + 1) (by omega)
    have h0 := ih k (by omega)
    simp only [frobeniusMajorant]
    have hD : 0 < 2 * ((k : ℝ) + 1) * (k + m + 1) := by positivity
    rw [div_le_iff₀ hD]
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
      div_nonneg (frobeniusMajorant_nonneg m hG hK i) (by positivity)
    have hρ : (0 : ℝ) < (3 / 5) ^ k := by positivity
    have hA : 0 ≤ K + (k : ℝ) * (k + 2 * m + 1) := by positivity
    calc (K + (k : ℝ) * (k + 2 * m + 1)) * frobeniusMajorant m G K (k + 2) +
          2 * G * frobeniusMajorant m G K (k + 1) + G * frobeniusMajorant m G K k
        ≤ (K + (k : ℝ) * (k + 2 * m + 1)) * (M * (3 / 5) ^ (k + 2)) +
          2 * G * (M * (3 / 5) ^ (k + 1)) + G * (M * (3 / 5) ^ k) := by gcongr
      _ = M * (3 / 5) ^ k * ((K + (k : ℝ) * (k + 2 * m + 1)) * (9 / 25) + 2 * G * (3 / 5) + G) := by
          ring
      _ ≤ M * (3 / 5) ^ k * (2 * ((k : ℝ) + 1) * (k + m + 1) * (27 / 125)) := by
          gcongr
          have hk1 : (1 : ℝ) ≤ k := by linarith
          have : 5 * (2 * (m : ℝ) + 1) + 5 * K + 31 * G ≤ k := by linarith
          nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ k by linarith)]
      _ = M * (3 / 5) ^ (k + 3) * (2 * ((k : ℝ) + 1) * (k + m + 1)) := by ring

/-- Shift of a coefficient sequence (multiplication of the series by the variable). -/
@[expose]
def coeffShift (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

/-- Multiplication of a power series by its variable. -/
private lemma hasSum_shift_mul_pow {u : ℕ → ℂ} {S z : ℂ} (h : HasSum (fun n => u n * z ^ n) S) :
    HasSum (fun n => coeffShift u n * z ^ n) (z * S) :=
  HasSum.mul_pow_shift (c := coeffShift u) h rfl

/-- Coefficients of `A f'' + B f' + C f` for quadratic `A, B, C` and `f = ∑ bₙ zⁿ`. -/
@[expose]
def odeSeriesCoeff (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  a0 * (((n : ℂ) + 1) * ((n : ℂ) + 2) * b (n + 2)) + a1 * ((n : ℂ) * ((n : ℂ) + 1) * b (n + 1)) +
    a2 * ((n : ℂ) * ((n : ℂ) - 1) * b n) + b0 * (((n : ℂ) + 1) * b (n + 1)) +
    b1 * ((n : ℂ) * b n) + b2 * coeffShift (fun n => (n : ℂ) * b n) n + c0 * b n +
    c1 * coeffShift b n + c2 * coeffShift (coeffShift b) n

/-- The defining equation of `odeSeriesCoeff`. -/
theorem odeSeriesCoeff_def (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    odeSeriesCoeff a0 a1 a2 b0 b1 b2 c0 c1 c2 b n =
      a0 * (((n : ℂ) + 1) * ((n : ℂ) + 2) * b (n + 2)) + a1 * ((n : ℂ) * ((n : ℂ) + 1) * b (n + 1))
        +
        a2 * ((n : ℂ) * ((n : ℂ) - 1) * b n) + b0 * (((n : ℂ) + 1) * b (n + 1)) +
        b1 * ((n : ℂ) * b n) + b2 * coeffShift (fun n => (n : ℂ) * b n) n + c0 * b n +
        c1 * coeffShift b n + c2 * coeffShift (coeffShift b) n := rfl

/-- The power series of `A f'' + B f' + C f` on the disc of convergence of `f`. -/
lemma hasSum_secondOrderOperator_coeff_mul_pow {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℂ} {b : ℕ → ℂ}
    {f : ℂ → ℂ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℂ b) 0 r) {z : ℂ} (hz : z ∈ Metric.eball 0 r) :
    HasSum (fun n => odeSeriesCoeff a0 a1 a2 b0 b1 b2 c0 c1 c2 b n * z ^ n)
      ((a0 + a1 * z + a2 * z ^ 2) * deriv (deriv f) z +
        (b0 + b1 * z + b2 * z ^ 2) * deriv f z + (c0 + c1 * z + c2 * z ^ 2) * f z) := by
  have hF := h.hasSum_mul_pow hz
  have hY := h.hasSum_z_mul_deriv hz
  have hD1 := h.deriv_ofScalars.hasSum_mul_pow hz
  have hD2 := h.deriv_ofScalars.deriv_ofScalars.hasSum_mul_pow hz
  have hZ2 := h.deriv_ofScalars.hasSum_z_mul_deriv hz
  have hX : HasSum (fun n : ℕ => (n : ℂ) * (n - 1) * b n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    have ht := HasSum.mul_pow_shift (c := fun n => (n : ℂ) * (n - 1) * b n)
      (s := z * deriv (deriv f) z) (by
        convert hZ2 using 1
        funext n; push_cast; ring) (by simp)
    convert ht using 1
    ring
  have hY1 := hasSum_shift_mul_pow hY
  have hF1 := hasSum_shift_mul_pow hF
  have hF2 := hasSum_shift_mul_pow hF1
  have hT := (((((((((hD2.mul_left a0).add (hZ2.mul_left a1)).add (hX.mul_left a2)).add
    (hD1.mul_left b0)).add (hY.mul_left b1)).add (hY1.mul_left b2)).add (hF.mul_left c0)).add
    (hF1.mul_left c1)).add (hF2.mul_left c2))
  convert hT using 1
  · funext n
    simp only [odeSeriesCoeff]
    push_cast
    ring
  · ring

/-- Coefficients of a power series vanishing on a ball vanish. -/
lemma eq_zero_of_hasSum_mul_pow_eq_zero {e : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => e n * z ^ n) 0) : e = 0 := by
  have hrad : ENNReal.ofReal r ≤ (ofScalars ℂ e).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have ht' : (t : ℝ) < r := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at ht
    have hs := (h (t : ℂ) (by simpa using ht')).summable.tendsto_atTop_zero.norm
    refine (ofScalars ℂ e).le_radius_of_tendsto (l := 0) ?_
    simpa [ofScalars_norm, norm_mul, norm_pow] using hs
  have hp : HasFPowerSeriesOnBall (fun _ => (0 : ℂ)) (ofScalars ℂ e) 0 (ENNReal.ofReal r) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.2 hr
      hasSum := fun {y} hy => by
        rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
        simpa [ofScalars_apply_eq, mul_comm] using h y hy }
  exact (ofScalars_series_eq_zero ℂ).1 hp.hasFPowerSeriesAt.eq_zero

/-- The Frobenius coefficients `f_n` of the solution at `z = 1` (in powers of `z - 1`). -/
@[expose]
def frobeniusCoeff (m : ℕ) (γ2 c : ℂ) (n : ℕ) : ℂ := frobeniusShiftedCoeff m γ2 c (n + 2)

/-- The defining equation of `frobeniusCoeff`. -/
theorem frobeniusCoeff_def (m : ℕ) (γ2 c : ℂ) (n : ℕ) :
    frobeniusCoeff m γ2 c n = frobeniusShiftedCoeff m γ2 c (n + 2) := rfl

/-- Uniform geometric bound `C (3/5)^n` for parameters in bounded sets. -/
lemma exists_norm_frobeniusCoeff_le_geometric_of_le (m : ℕ) {G K : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ2 c : ℂ, ‖γ2‖ ≤ G → ‖c‖ ≤ K →
      ∀ n, ‖frobeniusCoeff m γ2 c n‖ ≤ C * (3 / 5) ^ n := by
  obtain ⟨C, hC⟩ := exists_frobeniusMajorant_le_geometric m hG hK
  refine ⟨max C 0, le_max_right _ _, fun γ2 c hγ2 hc n => ?_⟩
  refine (norm_frobeniusShiftedCoeff_le_majorant m hγ2 hc (n + 2)).trans ((hC (n + 2)).trans ?_)
  rw [pow_add]
  have h1 : ((3 : ℝ) / 5) ^ 2 ≤ 1 := by norm_num
  have h2 : (0 : ℝ) ≤ (3 / 5) ^ n := by positivity
  calc C * ((3 / 5) ^ n * (3 / 5) ^ 2) ≤ max C 0 * ((3 / 5) ^ n * (3 / 5) ^ 2) := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * ((3 / 5) ^ n * 1) := by gcongr
    _ = _ := by ring

/-- Uniform geometric bound `C (3/5)^n` of the Frobenius coefficients for `‖c‖ ≤ K`. -/
lemma exists_norm_frobeniusCoeff_le_geometric (m : ℕ) (γ2 : ℂ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, ‖c‖ ≤ K → ∀ n, ‖frobeniusCoeff m γ2 c n‖ ≤ C * (3 / 5) ^ n := by
  obtain ⟨C, hC, h⟩ := exists_norm_frobeniusCoeff_le_geometric_of_le m (norm_nonneg γ2) hK
  exact ⟨C, hC, fun c => h γ2 c le_rfl⟩

/-- The Frobenius series `∑ f_n uⁿ`. -/
@[expose]
def frobeniusSeries (m : ℕ) (γ2 c : ℂ) (u : ℂ) : ℂ := ∑' n, frobeniusCoeff m γ2 c n * u ^ n

/-- The defining equation of `frobeniusSeries`. -/
theorem frobeniusSeries_def (m : ℕ) (γ2 c : ℂ) (u : ℂ) :
    frobeniusSeries m γ2 c u = ∑' n, frobeniusCoeff m γ2 c n * u ^ n := rfl

/-- The solution of the factor equation analytic at `z = 1` with value `1` there. -/
@[expose]
def frobeniusSolution (m : ℕ) (γ2 c : ℂ) (z : ℂ) : ℂ := frobeniusSeries m γ2 c (z - 1)

/-- The defining equation of `frobeniusSolution`. -/
theorem frobeniusSolution_def (m : ℕ) (γ2 c : ℂ) (z : ℂ) :
    frobeniusSolution m γ2 c z = frobeniusSeries m γ2 c (z - 1) := rfl

/-- A geometric bound `C ρⁿ` gives radius at least `ρ⁻¹`. -/
private lemma ofReal_inv_le_radius_ofScalars {b : ℕ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ n, ‖b n‖ ≤ C * ρ ^ n) :
    ENNReal.ofReal ρ⁻¹ ≤ (ofScalars ℂ b).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hρ.le)]
  refine (ofScalars ℂ b).le_radius_of_bound C fun n => ?_
  simp only [ofScalars_norm, NNReal.coe_mk]
  calc ‖b n‖ * ρ⁻¹ ^ n ≤ C * ρ ^ n * ρ⁻¹ ^ n := by gcongr; exact hb n
    _ = C := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]

/-- The Frobenius series converges on the disc of radius `5/3`. -/
lemma hasFPowerSeriesOnBall_frobeniusSeries (m : ℕ) (γ2 c : ℂ) :
    HasFPowerSeriesOnBall (frobeniusSeries m γ2 c) (ofScalars ℂ (frobeniusCoeff m γ2 c)) 0
        (ENNReal.ofReal (5 / 3)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_frobeniusCoeff_le_geometric m γ2 (norm_nonneg c)
  set p := ofScalars ℂ (frobeniusCoeff m γ2 c)
  have hrad : ENNReal.ofReal (5 / 3) ≤ p.radius := by
    have := ofReal_inv_le_radius_ofScalars (b := frobeniusCoeff m γ2 c) (ρ := 3 / 5)
        (by norm_num) (hC c le_rfl)
    norm_num at this ⊢
    exact this
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (5 / 3) := by norm_num
  have h := (p.hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
  have hsum : p.sum = frobeniusSeries m γ2 c := by
    funext z
    simp [p, FormalMultilinearSeries.sum, frobeniusSeries, mul_comm]
  rwa [hsum] at h

/-- The Frobenius coefficients satisfy the recurrence of the factor equation at `z = 1`. -/
private lemma frobeniusCoeff_recurrence (m : ℕ) (γ2 c : ℂ) (n : ℕ) :
    odeSeriesCoeff 0 (-2) (-1) (-2 * ((m : ℂ) + 1)) (-2 * ((m : ℂ) + 1)) 0 c (-2 * γ2) (-γ2)
      (frobeniusCoeff m γ2 c) n = 0 := by
  have hs1 : coeffShift (frobeniusCoeff m γ2 c) n = frobeniusShiftedCoeff m γ2 c (n + 1) := by
    rcases n with _ | n
    · simp [coeffShift, frobeniusShiftedCoeff]
    · simp [coeffShift, frobeniusCoeff]
  have hs2 : coeffShift (coeffShift (frobeniusCoeff m γ2 c)) n =
      frobeniusShiftedCoeff m γ2 c n := by
    rcases n with _ | _ | n
    · simp [coeffShift, frobeniusShiftedCoeff]
    · simp [coeffShift, frobeniusShiftedCoeff]
    · simp [coeffShift, frobeniusCoeff]
  simp only [odeSeriesCoeff, hs1, hs2]
  simp only [frobeniusCoeff]
  have hrec : frobeniusShiftedCoeff m γ2 c (n + 1 + 2) =
      ((c - (n : ℂ) * (n + 2 * m + 1)) * frobeniusShiftedCoeff m γ2 c (n + 2) -
      2 * γ2 * frobeniusShiftedCoeff m γ2 c (n + 1) - γ2 * frobeniusShiftedCoeff m γ2 c n) /
          (2 * ((n : ℂ) + 1) * (n + m + 1)) := rfl
  have hD : (2 * ((n : ℂ) + 1) * (n + m + 1)) ≠ 0 := by
    have : (2 * ((n : ℝ) + 1) * (n + m + 1)) ≠ 0 := by positivity
    exact_mod_cast this
  have hm : (2 * ((n : ℂ) + 1) * (n + m + 1)) * frobeniusShiftedCoeff m γ2 c (n + 1 + 2) =
      (c - (n : ℂ) * (n + 2 * m + 1)) * frobeniusShiftedCoeff m γ2 c (n + 2) -
      2 * γ2 * frobeniusShiftedCoeff m γ2 c (n + 1) - γ2 * frobeniusShiftedCoeff m γ2 c n := by
    rw [hrec, mul_div_cancel₀ _ hD]
  linear_combination (-1 : ℂ) * hm

/-- The Frobenius series solves the factor equation in the variable `u = z - 1`. -/
private lemma frobeniusSeries_ode (m : ℕ) (γ2 c : ℂ) {u : ℂ} (hu : ‖u‖ < 5 / 3) :
    (-2 * u - u ^ 2) * deriv (deriv (frobeniusSeries m γ2 c)) u -
      2 * ((m : ℂ) + 1) * (1 + u) * deriv (frobeniusSeries m γ2 c) u +
      (c - 2 * γ2 * u - γ2 * u ^ 2) * frobeniusSeries m γ2 c u = 0 := by
  have hz : u ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (5 / 3)) := by
    rw [Metric.eball_ofReal, mem_ball_zero_iff]; exact hu
  have h := hasSum_secondOrderOperator_coeff_mul_pow (a0 := 0) (a1 := -2) (a2 := -1)
      (b0 := -2 * ((m : ℂ) + 1))
    (b1 := -2 * ((m : ℂ) + 1)) (b2 := 0) (c0 := c) (c1 := -2 * γ2) (c2 := -γ2)
    (hasFPowerSeriesOnBall_frobeniusSeries m γ2 c) hz
  simp only [frobeniusCoeff_recurrence, zero_mul] at h
  have := h.unique hasSum_zero
  linear_combination this

/-- Derivative of a translate. -/
lemma deriv_comp_sub_one {f : ℂ → ℂ} (z : ℂ) : deriv (fun w => f (w - 1)) z = deriv f (z - 1) :=
  deriv_comp_sub_const (f := f) (a := 1) (x := z)

/-- The Frobenius solution solves the factor equation on the disc `|z - 1| < 5/3`. -/
private lemma frobeniusSolution_ode (m : ℕ) (γ2 c : ℂ) {z : ℂ} (hz : ‖z - 1‖ < 5 / 3) :
    (1 - z ^ 2) * deriv (deriv (frobeniusSolution m γ2 c)) z - 2 * ((m : ℂ) + 1) * z *
        deriv (frobeniusSolution m γ2 c) z +
      (c + γ2 * (1 - z ^ 2)) * frobeniusSolution m γ2 c z = 0 := by
  have e1 : deriv (frobeniusSolution m γ2 c) = fun w => deriv (frobeniusSeries m γ2 c) (w - 1) := by
    funext w; exact deriv_comp_sub_one (f := frobeniusSeries m γ2 c) w
  have e2 : deriv (deriv (frobeniusSolution m γ2 c)) z =
      deriv (deriv (frobeniusSeries m γ2 c)) (z - 1) := by
    rw [e1]; exact deriv_comp_sub_one (f := deriv (frobeniusSeries m γ2 c)) z
  rw [e2, e1]
  have h := frobeniusSeries_ode m γ2 c hz
  simp only [frobeniusSolution]
  linear_combination h

/-- The factor equation `(1-z²) f'' - 2(m+1) z f' + (c + γ²(1-z²)) f = 0` on `U`. -/
@[expose]
def IsFactorSolution (m : ℕ) (γ2 c : ℂ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, (1 - z ^ 2) * deriv (deriv f) z - 2 * ((m : ℂ) + 1) * z * deriv f z +
    (c + γ2 * (1 - z ^ 2)) * f z = 0

/-- The defining property of `IsFactorSolution`. -/
theorem isFactorSolution_iff (m : ℕ) (γ2 c : ℂ) (U : Set ℂ) (f : ℂ → ℂ) :
    IsFactorSolution m γ2 c U f ↔
      ∀ z ∈ U, (1 - z ^ 2) * deriv (deriv f) z - 2 * ((m : ℂ) + 1) * z * deriv f z +
        (c + γ2 * (1 - z ^ 2)) * f z = 0 := Iff.rfl

/-- The Frobenius solution solves the factor equation on `|z - 1| < 5/3`. -/
lemma frobeniusSolution_isFactorSolution (m : ℕ) (γ2 c : ℂ) : IsFactorSolution m γ2 c
    (Metric.ball 1 (5 / 3)) (frobeniusSolution m γ2 c) :=
  fun z hz => frobeniusSolution_ode m γ2 c (by simpa [dist_eq_norm] using hz)

/-- `F(0) = 1`. -/
private lemma frobeniusSeries_zero (m : ℕ) (γ2 c : ℂ) : frobeniusSeries m γ2 c 0 = 1 := by
  simp only [frobeniusSeries]
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [frobeniusCoeff, frobeniusShiftedCoeff]

/-- `Y(1) = 1`. -/
lemma frobeniusSolution_one (m : ℕ) (γ2 c : ℂ) : frobeniusSolution m γ2 c 1 = 1 := by
  simp [frobeniusSolution, frobeniusSeries_zero]

/-- The Frobenius series is analytic on its disc. -/
private lemma analyticOnNhd_frobeniusSeries (m : ℕ) (γ2 c : ℂ) :
    AnalyticOnNhd ℂ (frobeniusSeries m γ2 c) (Metric.ball 0 (5 / 3)) := fun u hu =>
  (hasFPowerSeriesOnBall_frobeniusSeries m γ2 c).analyticAt_of_mem (by rwa [Metric.eball_ofReal])

/-- The Frobenius solution is analytic on `|z - 1| < 5/3`. -/
lemma analyticOnNhd_frobeniusSolution (m : ℕ) (γ2 c : ℂ) :
    AnalyticOnNhd ℂ (frobeniusSolution m γ2 c) (Metric.ball 1 (5 / 3)) := by
  intro z hz
  have h := analyticOnNhd_frobeniusSeries m γ2 c (z - 1) (by simpa [dist_eq_norm] using hz)
  exact h.comp (f := fun w : ℂ => w - 1) (by fun_prop)

/-- The normalized coefficient `p` of `f'' = p f' + q f`. -/
@[expose]
def factorNormalP (m : ℕ) (z : ℂ) : ℂ := 2 * ((m : ℂ) + 1) * z / (1 - z ^ 2)

/-- The defining equation of `factorNormalP`. -/
theorem factorNormalP_def (m : ℕ) (z : ℂ) :
    factorNormalP m z = 2 * ((m : ℂ) + 1) * z / (1 - z ^ 2) := rfl

/-- The normalized coefficient `q` of `f'' = p f' + q f`. -/
@[expose]
def factorNormalQ (γ2 c : ℂ) (z : ℂ) : ℂ := -(c + γ2 * (1 - z ^ 2)) / (1 - z ^ 2)

/-- The defining equation of `factorNormalQ`. -/
theorem factorNormalQ_def (γ2 c : ℂ) (z : ℂ) :
    factorNormalQ γ2 c z = -(c + γ2 * (1 - z ^ 2)) / (1 - z ^ 2) := rfl

/-- The factor equation in the normalized form `f'' = p f' + q f`. -/
private lemma isFactorSolution_normal_form {m : ℕ} {γ2 c : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsFactorSolution m γ2 c U f)
    {z : ℂ} (hz : z ∈ U) (h1 : 1 - z ^ 2 ≠ 0) :
    deriv (deriv f) z = factorNormalP m z * deriv f z + factorNormalQ γ2 c z * f z := by
  have := hf z hz
  simp only [factorNormalP, factorNormalQ]
  field_simp
  linear_combination this

/-- Smoothness of `p` away from `±1`. -/
private lemma contDiffAt_factorNormalP (m : ℕ) {z : ℂ} (h1 : 1 - z ^ 2 ≠ 0) : ContDiffAt ℂ ∞
    (factorNormalP m) z := by
  unfold factorNormalP
  exact ContDiffAt.div (by fun_prop) (by fun_prop) h1

/-- Smoothness of `q` away from `±1`. -/
private lemma contDiffAt_factorNormalQ (γ2 c : ℂ) {z : ℂ} (h1 : 1 - z ^ 2 ≠ 0) :
    ContDiffAt ℂ ∞ (factorNormalQ γ2 c) z := by
  unfold factorNormalQ
  exact ContDiffAt.div (by fun_prop) (by fun_prop) h1

/-- Uniqueness for the factor equation on a preconnected open set avoiding `±1`. -/
lemma isFactorSolution_eqOn_of_eq_of_deriv_eq {m : ℕ} {γ2 c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U)
    (h1 : ∀ z ∈ U, 1 - z ^ 2 ≠ 0) {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (hfs : IsFactorSolution m γ2 c U f)
        (hgs : IsFactorSolution m γ2 c U g) {x₀ : ℂ}
    (hx₀ : x₀ ∈ U) (h₀ : f x₀ = g x₀) (h₁ : deriv f x₀ = deriv g x₀) : EqOn f g U :=
  ODE.eqOn_of_ode hU hU' hf hg hx₀ (contDiffAt_factorNormalP m (h1 x₀ hx₀))
    (contDiffAt_factorNormalQ γ2 c (h1 x₀ hx₀))
        (fun z hz => isFactorSolution_normal_form hfs hz (h1 z hz))
    (fun z hz => isFactorSolution_normal_form hgs hz (h1 z hz)) h₀ h₁

/-- Local uniqueness at a regular point. -/
lemma isFactorSolution_eventuallyEq_of_eq_of_deriv_eq {m : ℕ} {γ2 c x₀ : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 x₀)
    (h1 : 1 - x₀ ^ 2 ≠ 0) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x₀)
    (hg : AnalyticAt ℂ g x₀) (hfs : IsFactorSolution m γ2 c U f) (hgs : IsFactorSolution m γ2 c U g)
    (h₀ : f x₀ = g x₀) (h₁ : deriv f x₀ = deriv g x₀) : f =ᶠ[𝓝 x₀] g := by
  have hne : ∀ᶠ z in 𝓝 x₀, 1 - z ^ 2 ≠ 0 :=
    ((continuous_const.sub (continuous_pow 2)).continuousAt.eventually_ne h1)
  exact ODE.eventuallyEq_of_eventuallyEq_ode hf hg (contDiffAt_factorNormalP m h1)
    (contDiffAt_factorNormalQ γ2 c h1)
    (by filter_upwards [hU, hne] with z hz hz1 using isFactorSolution_normal_form hfs hz hz1)
    (by filter_upwards [hU, hne] with z hz hz1 using isFactorSolution_normal_form hgs hz hz1) h₀ h₁

/-- The reflection `z ↦ s f(-z)` preserves the factor equation. -/
lemma isFactorSolution_reflect {m : ℕ} {γ2 c : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsFactorSolution m γ2 c U f)
    (s : ℂ) : IsFactorSolution m γ2 c ((fun z => -z) ⁻¹' U) (fun z => s * f (-z)) := by
  intro z hz
  have e1 : deriv (fun w => s * f (-w)) = fun w => -(s * deriv f (-w)) := by
    funext w
    rw [deriv_const_mul_field']
    simp only
    rw [deriv_comp_neg]; ring
  have e2 : deriv (deriv (fun w => s * f (-w))) z = s * deriv (deriv f) (-z) := by
    rw [e1, deriv.fun_neg, deriv_const_mul_field']
    simp only
    rw [deriv_comp_neg]; ring
  rw [e2, e1]
  have := hf (-z) hz
  linear_combination s * this

/-- `1 - z² ≠ 0` in the open unit disc. -/
private lemma one_sub_sq_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ^ 2 ≠ 0 := by
  intro h
  have h2 : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, show z ^ 2 = 1 by linear_combination -h, norm_one]
  nlinarith [norm_nonneg z]

/-- An entire solution vanishing to first order at `0` vanishes. -/
theorem isFactorSolution_eq_zero_of_data_zero {m : ℕ} {γ2 c : ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hgs : IsFactorSolution m γ2 c univ g) (h0 : g 0 = 0) (h1 : deriv g 0 = 0) : g = 0 := by
  have hA : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hB : EqOn g (fun _ => 0) (Metric.ball 0 1) := by
    refine isFactorSolution_eqOn_of_eq_of_deriv_eq (m := m) (γ2 := γ2) (c := c) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun z hz => one_sub_sq_ne_zero_of_norm_lt_one (by simpa using hz)) (fun z _ => hA z trivial)
      (fun z _ => analyticAt_const) (fun z _ => hgs z trivial) (fun z _ => by simp)
      (Metric.mem_ball_self one_pos) h0 (by simpa using h1)
  have hev : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz using hB hz
  funext z
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hev
    (mem_univ z)

/-- The Wronskian of an entire solution with the Frobenius solution vanishes at `0`. -/
theorem isFactorSolution_wronskian_frobeniusSolution_zero {m : ℕ} {γ2 c : ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hgs : IsFactorSolution m γ2 c univ g) :
    g 0 * deriv (frobeniusSolution m γ2 c) 0 = deriv g 0 * frobeniusSolution m γ2 c 0 := by
  set Y := frobeniusSolution m γ2 c
  set B : Set ℂ := Metric.ball 1 (5 / 3)
  have hg' : Differentiable ℂ (deriv g) := fun z => (hg.analyticAt z).deriv.differentiableAt
  set W : ℂ → ℂ := fun z => (1 - z ^ 2) ^ (m + 1) * (g z * deriv Y z - deriv g z * Y z)
  have hW : ∀ z ∈ B, HasDerivAt W 0 z := by
    intro z hz
    have hY := analyticOnNhd_frobeniusSolution m γ2 c z hz
    have d1 := hY.differentiableAt.hasDerivAt
    have d2 := hY.deriv.differentiableAt.hasDerivAt
    have g1 := (hg z).hasDerivAt
    have g2 := (hg' z).hasDerivAt
    have hp : HasDerivAt (fun w : ℂ => (1 - w ^ 2) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - z ^ 2) ^ m * (-(2 * z))) z := by
      have := ((hasDerivAt_pow 2 z).const_sub 1).pow (m + 1)
      convert this using 1; push_cast; ring
    have h := hp.mul ((g1.mul d2).sub (g2.mul d1))
    have eY := frobeniusSolution_isFactorSolution m γ2 c z hz
    have eg := hgs z trivial
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    linear_combination (1 - z ^ 2) ^ m * (g z * eY - Y z * eg)
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := W)
    (convex_ball (1 : ℂ) (5 / 3)).isPreconnected
    (fun z hz => (hW z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hW z hz).deriv) (x := 0) (y := 1)
    (by simp; norm_num) (by simp)
  simp only [W] at hc
  norm_num at hc
  linear_combination hc

/-- **Entire solutions force `Y(0) Y'(0) = 0`.** -/
theorem frobeniusSolution_mul_deriv_zero_eq_zero {m : ℕ} {γ2 c : ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hgs : IsFactorSolution m γ2 c univ g) (hne : g ≠ 0) :
    frobeniusSolution m γ2 c 0 * deriv (frobeniusSolution m γ2 c) 0 = 0 := by
  have h1 := isFactorSolution_wronskian_frobeniusSolution_zero hg hgs
  have hh : Differentiable ℂ (fun z => 1 * g (-z)) := by
    have := hg.comp differentiable_neg; simpa [Function.comp_def] using this
  have hhs : IsFactorSolution m γ2 c univ (fun z => 1 * g (-z)) := by
    simpa using isFactorSolution_reflect hgs 1
  have h2 := isFactorSolution_wronskian_frobeniusSolution_zero hh hhs
  have e : deriv (fun z => 1 * g (-z)) 0 = -deriv g 0 := by
    simp only [one_mul]; rw [deriv_comp_neg]; simp
  rw [e] at h2
  simp only [neg_zero, one_mul] at h2
  have ha : g 0 * deriv (frobeniusSolution m γ2 c) 0 = 0 := by linear_combination (h1 + h2) / 2
  have hb : deriv g 0 * frobeniusSolution m γ2 c 0 = 0 := by linear_combination (h2 - h1) / 2
  by_contra hY
  rcases mul_ne_zero_iff.1 hY with ⟨hY0, hY1⟩
  exact hne (isFactorSolution_eq_zero_of_data_zero hg hgs ((mul_eq_zero.1 ha).resolve_right hY1)
    ((mul_eq_zero.1 hb).resolve_right hY0))

end DLMF.Spheroidal
end
