/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMFMathlib.Analysis.ODE.CircuitMonodromy
import DLMFMathlib.Analysis.Normed.Field.RelativeErrorQuotient
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import DLMFMathlib.Analysis.ODE.ResonantCoefficients
import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Complex.TaylorSeries
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Simple-pole circuit coefficients and their quantitative denominator

Olver, *Asymptotics and Special Functions*, Chapter 13, §§4–6,
pp. 483–491. The recessive solution is the
Frobenius series with Bessel-I normalization. The second solution's
coefficient is computed from its continued solution matrix.
-/

public noncomputable section
open Complex Filter Set DLMF.Bessel
open scoped Topology Nat
namespace DLMF.AsymptoticApproximations.SimplePoleConnection

/-- The normalized simple-pole potential, with u absorbed into the coordinate.
Olver, Chapter 13, §4, pp. 483–486. -/
@[expose]
def potential (ν : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 / (4 * z) + ((ν : ℂ) ^ 2 - 1) / (4 * z ^ 2) + ψ z / z

/-- The normalized recessive Frobenius coefficients.
Olver, Chapter 13, §4. For ν≥0 every recurrence denominator is nonzero. -/
@[expose]
def coefficient (ν : ℝ) (ψ : ℂ → ℂ) : ℕ → ℂ
  | 0 => (2 : ℂ) ^ (-(ν : ℂ)) / Gamma ((ν : ℂ) + 1)
  | n + 1 => (coefficient ν ψ n / 4 + ∑ k : Fin (n + 1),
      iteratedDeriv k ψ 0 / k.val.factorial * coefficient ν ψ (n - k)) /
        ((n + 1 : ℂ) * (n + 1 + ν))

/-- The recessive solution on the logarithmic cover, with leading coefficient
2^(-ν)/Gamma(ν+1). Olver, Chapter 13, §4. -/
@[expose]
def recessive (ν : ℝ) (ψ : ℂ → ℂ) (w : ℂ) : ℂ :=
  exp (((1 + (ν : ℂ)) / 2) * w) * ∑' n : ℕ, coefficient ν ψ n * exp w ^ n

/-- The canonical Bessel-I comparison on the same logarithmic sheet. -/
@[expose]
def comparisonRecessive (ν : ℝ) (w : ℂ) : ℂ :=
  exp (w / 2) * DLMF.Bessel.besselIOnLog ν (w / 2)

/-- The canonical Bessel-K comparison on the same logarithmic sheet. -/
@[expose]
def comparisonDominant (ν : ℝ) (w : ℂ) : ℂ :=
  exp (w / 2) * DLMF.Bessel.besselKOnLog ν (w / 2)

/-- The relative recessive error. -/
@[expose]
def recessiveError (ν : ℝ) (ψ : ℂ → ℂ) (w : ℂ) : ℂ :=
  recessive ν ψ w / comparisonRecessive ν w - 1

/-- The relative dominant error of a reference-selected solution. -/
@[expose]
def dominantError (ν : ℝ) (S : ℂ → ℂ) (w : ℂ) : ℂ :=
  S w / comparisonDominant ν w - 1

/-- The upper-right entry of the continued fundamental matrix is A.
Olver, Chapter 13, §4. Nonzero Wronskian hypotheses are retained by theorems. -/
@[expose]
def monodromyCoefficient (ν : ℝ) (ψ S : ℂ → ℂ) (w₀ : ℂ) : ℂ :=
  Complex.CircuitMonodromy.circuitMatrix ![recessive ν ψ, S] w₀ 0 1

/-- The defining simple-pole potential. -/
theorem potential_def (ν : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : potential ν ψ z =
    1 / (4 * z) + ((ν : ℂ) ^ 2 - 1) / (4 * z ^ 2) + ψ z / z := rfl

/-- The defining leading Frobenius normalization. -/
theorem coefficient_zero (ν : ℝ) (ψ : ℂ → ℂ) : coefficient ν ψ 0 =
    (2 : ℂ) ^ (-(ν : ℂ)) / Gamma ((ν : ℂ) + 1) := by
  rw [coefficient]

/-- The defining finite Frobenius recurrence. -/
theorem coefficient_succ (ν : ℝ) (ψ : ℂ → ℂ) (n : ℕ) : coefficient ν ψ (n + 1) =
    (coefficient ν ψ n / 4 + ∑ k : Fin (n + 1),
      iteratedDeriv k ψ 0 / k.val.factorial * coefficient ν ψ (n - k)) /
        ((n + 1 : ℂ) * (n + 1 + ν)) := by
  rw [coefficient]

/-- The defining logarithmic-cover series. -/
theorem recessive_def (ν : ℝ) (ψ : ℂ → ℂ) (w : ℂ) : recessive ν ψ w =
    exp (((1 + (ν : ℂ)) / 2) * w) * ∑' n : ℕ, coefficient ν ψ n * exp w ^ n := rfl

/-- The defining Bessel-I comparison. -/
theorem comparisonRecessive_def (ν : ℝ) (w : ℂ) : comparisonRecessive ν w =
    exp (w / 2) * DLMF.Bessel.besselIOnLog ν (w / 2) := rfl

/-- The defining Bessel-K comparison. -/
theorem comparisonDominant_def (ν : ℝ) (w : ℂ) : comparisonDominant ν w =
    exp (w / 2) * DLMF.Bessel.besselKOnLog ν (w / 2) := rfl

/-- The defining relative recessive error. -/
theorem recessiveError_def (ν : ℝ) (ψ : ℂ → ℂ) (w : ℂ) : recessiveError ν ψ w =
    recessive ν ψ w / comparisonRecessive ν w - 1 := rfl

/-- The defining relative dominant error. -/
theorem dominantError_def (ν : ℝ) (S : ℂ → ℂ) (w : ℂ) :
    dominantError ν S w = S w / comparisonDominant ν w - 1 := rfl

/-- The defining circuit coefficient. -/
theorem monodromyCoefficient_def (ν : ℝ) (ψ S : ℂ → ℂ) (w₀ : ℂ) :
    monodromyCoefficient ν ψ S w₀ =
      Complex.CircuitMonodromy.circuitMatrix ![recessive ν ψ, S] w₀ 0 1 := rfl

/-- The Taylor coefficients at the origin of `-z ^ 2 * potential ν ψ z`. -/
def potentialCoefficient (ν : ℝ) (ψ : ℂ → ℂ) : ℕ → ℂ
  | 0 => -(((ν : ℂ) ^ 2 - 1) / 4)
  | n + 1 => -((if n = 0 then 1 / 4 else 0) + iteratedDeriv n ψ 0 / n !)

/-- The Taylor series of `-z ^ 2 * potential ν ψ z` converges on the coefficient disc. -/
theorem hasSum_potentialCoefficient {ν R : ℝ} {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n => potentialCoefficient ν ψ n * z ^ n)
      (-(((ν : ℂ) ^ 2 - 1) / 4) - z / 4 - z * ψ z) := by
  have ht := Complex.hasSum_taylorSeries_on_ball hψ.differentiableOn (c := 0) (z := z)
    (by simpa using hz)
  have h1 : HasSum (fun n : ℕ => if n = 0 then z / 4 else 0) (z / 4) := hasSum_ite_eq 0 _
  have h2 := (h1.add (ht.mul_left z)).neg
  rw [← hasSum_nat_add_iff' 1]
  convert h2 using 1
  · funext n
    simp only [potentialCoefficient, sub_zero, smul_eq_mul]
    split_ifs with h
    · subst h
      simp
      ring
    · ring
  · simp [potentialCoefficient]
    ring

/-- The recessive coefficients satisfy the Frobenius convolution recurrence with
indicial factor `n (n + ν)`. -/
theorem coefficient_recurrence {ν : ℝ} (hν : 0 ≤ ν) (ψ : ℂ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℂ) * (n + ν)) * coefficient ν ψ n =
      -∑ j ∈ Finset.range n, coefficient ν ψ j *
        (((1 + ν) / 2 + j) * 0 + potentialCoefficient ν ψ (n - j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : ((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) + ν) ≠ 0 := by
    norm_cast
    positivity
  rw [coefficient_succ, ← Finset.sum_range_reflect, Fin.sum_univ_eq_sum_range
    (fun k => iteratedDeriv k ψ 0 / k ! * coefficient ν ψ (m - k))]
  push_cast at hd ⊢
  rw [mul_div_cancel₀ _ hd]
  have hterm : ∀ j ∈ Finset.range (m + 1), coefficient ν ψ (m - j) *
      (((1 + ν) / 2 + ((m - j : ℕ) : ℂ)) * 0 +
        potentialCoefficient ν ψ (m + 1 - (m - j))) =
      -((if j = 0 then coefficient ν ψ m / 4 else 0) +
        iteratedDeriv j ψ 0 / j ! * coefficient ν ψ (m - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show m + 1 - (m - j) = j + 1 by omega, potentialCoefficient]
    split_ifs with h
    · subst h; simp; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (m + 1)) 0]
  simp

/-- The recessive coefficients have geometric bounds at every radius below `R`. -/
theorem norm_coefficient_le {ν R : ℝ} (hν : 0 ≤ ν) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖coefficient ν ψ n‖ ≤ C / r ^ n := by
  have hrn : ‖(r : ℂ)‖ < R := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR
  have hq : Summable
      (fun n => ‖(1 + ν) / 2 * (0 : ℂ) + potentialCoefficient ν ψ n‖ * r ^ n) := by
    simpa only [mul_zero, zero_add, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
      abs_of_pos hr] using (hasSum_potentialCoefficient (ν := ν) hψ hrn).summable.norm
  refine exists_pos_norm_le_div_pow_of_convolution_recurrence (p := fun _ => 0)
    (d := fun n => (n : ℂ) * (n + ν)) hr one_pos (by simp) hq (fun n _ => ?_)
    (fun n hn => coefficient_recurrence hν ψ n hn)
  have he : (n : ℂ) * (n + ν) = ((n * (n + ν) : ℝ) : ℂ) := by push_cast; ring
  rw [he, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- The recessive Frobenius series converges absolutely at every radius below `R`. -/
theorem summable_norm_coefficient_mul_pow {ν R : ℝ} (hν : 0 ≤ ν) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) {r : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    Summable (fun n => ‖coefficient ν ψ n‖ * r ^ n) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans_lt hrs
  obtain ⟨C, _, hbound⟩ := norm_coefficient_le hν hψ hs hsR
  refine ((summable_geometric_of_lt_one (div_nonneg hr hs.le)
    ((div_lt_one hs).mpr hrs)).mul_left C).of_nonneg_of_le (fun _ => by positivity)
    fun n => ?_
  calc ‖coefficient ν ψ n‖ * r ^ n ≤ (C / s ^ n) * r ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr _)
    _ = C * (r / s) ^ n := by rw [div_pow]; ring

open Complex.CircuitMonodromy in
/-- For a lifted equation without first-order coefficient, `W' = W`, so the
Wronskian of two lifted solutions is `exp w` times a constant. -/
theorem liftedWronskian_eq_mul_exp {R : ℝ} (hR : 0 < R) {q f g : ℂ → ℂ}
    (hf : IsLiftedSolution (fun _ => 0) q R f) (hg : IsLiftedSolution (fun _ => 0) q R g)
    {w₀ w : ℂ} (hw₀ : w₀ ∈ logDomain R) (hw : w ∈ logDomain R) :
    f w * deriv g w - g w * deriv f w =
      (f w₀ * deriv g w₀ - g w₀ * deriv f w₀) * exp (w - w₀) := by
  simp only [← ODE.wronskian_def]
  have hder : ∀ z ∈ logDomain R,
      HasDerivAt (fun z => exp (-z) * ODE.wronskian f g z) 0 z := by
    intro z hz
    have hfz := hf.1 z hz
    have hgz := hg.1 z hz
    have hW := ODE.hasDerivAt_wronskian hfz.differentiableAt.hasDerivAt
      hgz.differentiableAt.hasDerivAt hfz.deriv.differentiableAt.hasDerivAt
      hgz.deriv.differentiableAt.hasDerivAt
    refine (((hasDerivAt_neg z).cexp).mul hW).congr_deriv ?_
    rw [hf.deriv_deriv hz, hg.deriv_deriv hz, ODE.wronskian_def]
    simp
    ring
  have hc := (isOpen_logDomain R).is_const_of_deriv_eq_zero
    (convex_logDomain hR).isPreconnected (fun z hz => (hder z hz).differentiableAt
      |>.differentiableWithinAt) (fun z hz => (hder z hz).deriv) hw hw₀
  have hexp : exp (w - w₀) = exp w * exp (-w₀) := by rw [sub_eq_add_neg, exp_add]
  have hW : ODE.wronskian f g w = exp w * (exp (-w) * ODE.wronskian f g w) := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [hW, hc, hexp]
  ring

/-- The normalized simple-pole potential is analytic on the punctured coefficient disc. -/
theorem analyticOnNhd_neg_potential {ν R : ℝ} {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) :
    AnalyticOnNhd ℂ (fun z => -potential ν ψ z) (Metric.ball 0 R \ {0}) := by
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hψz := hψ z hz.1
  have h4 : (4 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have h4' : (4 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
  exact (((analyticAt_const.div (analyticAt_const.mul analyticAt_id) h4).add
    (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2)) h4')).add
    (hψz.div analyticAt_id hz0)).neg

/-- The Frobenius series converges on the full coefficient disc and solves the
normalized equation. Olver, Chapter 13, §4, pp. 483–486. -/
theorem recessive_isLiftedSolution {ν R : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) :
    Complex.CircuitMonodromy.IsLiftedSolution (fun _ => 0) (fun z => -potential ν ψ z)
      R (recessive ν ψ) := by
  have hY := FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hR
    fun r hr hrR => summable_norm_coefficient_mul_pow hν hψ hr hrR
  set Y : ℂ → ℂ := fun z => ∑' n, coefficient ν ψ n * z ^ n
  have hrec (n : ℕ) : ((1 + ν) / 2 + n) * ((1 + ν) / 2 + n - 1) * coefficient ν ψ n +
      ∑ j ∈ Finset.range (n + 1), coefficient ν ψ j *
        (((1 + ν) / 2 + j) * (fun _ => (0 : ℂ)) (n - j) + potentialCoefficient ν ψ (n - j)) =
        (fun _ => (0 : ℂ)) n := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [potentialCoefficient]
      ring
    · have h := coefficient_recurrence hν ψ n hn
      have h0 : potentialCoefficient ν ψ 0 = -(((ν : ℂ) ^ 2 - 1) / 4) := rfl
      simp only [mul_zero, zero_add] at h ⊢
      rw [h0]
      linear_combination h
  have hE : ∀ z ∈ Metric.ball (0 : ℂ) R, z ^ 2 * deriv (deriv Y) z +
      z * (2 * ((1 + ν) / 2) + (fun _ => (0 : ℂ)) z) * deriv Y z +
      ((1 + ν) / 2 * ((1 + ν) / 2 - 1) + (1 + ν) / 2 * (fun _ => (0 : ℂ)) z +
        (fun z => -(((ν : ℂ) ^ 2 - 1) / 4) - z / 4 - z * ψ z) z) * Y z = 0 := by
    intro z hz
    have hz' : ‖z‖ < R := by simpa using hz
    have hball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      simpa only [Metric.eball_ofReal] using hz
    exact hY.frobenius_equation_of_coefficient_recurrence (p := fun _ => 0)
      (q := potentialCoefficient ν ψ) (b := fun _ => 0) (P := 0) (B := 0) hball (by simp)
      (hasSum_potentialCoefficient hψ hz') (by simp) hrec
  have hL := Complex.CircuitMonodromy.isLiftedSolution_exp_mul_comp
    (by simpa only [Metric.eball_ofReal] using hY.analyticOnNhd) hE
  convert hL using 1
  · funext z
    simp
  · funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [potential]
    · simp only [potential]
      field_simp
      ring
  · rfl

/-- The exact all-circuit recessive multiplier. Olver, Chapter 13, §4. -/
theorem recessive_add_circuit (ν : ℝ) (ψ : ℂ → ℂ) (w : ℂ) (m : ℤ) :
    recessive ν ψ (w + 2 * Real.pi * I * m) =
      exp ((1 + (ν : ℂ)) * m * Real.pi * I) * recessive ν ψ w := by
  have hperiod : exp (2 * Real.pi * I * m) = 1 := by
    convert exp_int_mul_two_pi_mul_I m using 1
    congr 1
    ring
  have hsum : (fun n : ℕ => coefficient ν ψ n *
      exp (w + 2 * Real.pi * I * m) ^ n) =
        (fun n : ℕ => coefficient ν ψ n * exp w ^ n) := by
    funext n
    rw [exp_add, hperiod, mul_one]
  simp only [recessive]
  rw [hsum, show (1 + (ν : ℂ)) / 2 * (w + 2 * Real.pi * I * m) =
    (1 + (ν : ℂ)) * m * Real.pi * I + (1 + (ν : ℂ)) / 2 * w by ring, exp_add]
  ring

/-- If the first column of a fundamental matrix is multiplied by `κ` along a circuit, the
circuit matrix has first column `(κ, 0)`. -/
private lemma circuitMatrix_first_column {a a' b b' m00 m10 κ : ℂ}
    (hdet : a * b' - b * a' ≠ 0) (e00 : κ * a = a * m00 + b * m10)
    (e10 : κ * a' = a' * m00 + b' * m10) : m10 = 0 ∧ m00 = κ := by
  constructor
  · have h : m10 * (a * b' - b * a') = 0 := by linear_combination (-a) * e10 + a' * e00
    exact (mul_eq_zero.mp h).resolve_right hdet
  · have h : (m00 - κ) * (a * b' - b * a') = 0 := by linear_combination (-b') * e00 + b * e10
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hdet)

/-- `e^{(1+ν)πi} · (-e^{-πiν}) = 1`. -/
private lemma exp_circuit_mul_neg_exp (ν : ℝ) :
    exp ((1 + (ν : ℂ)) * Real.pi * I) * -exp (-Real.pi * I * ν) = 1 := by
  rw [mul_neg, ← exp_add, show (1 + (ν : ℂ)) * Real.pi * I + -Real.pi * I * ν =
    Real.pi * I by ring, exp_pi_mul_I, neg_neg]

/-- Independence from the recessive Frobenius solution is the nonzero dominant
coefficient condition. Its exact circuit is A*R-exp(-pi*i*nu)*S.
Olver, Chapter 13, §4, pp. 483–486. -/
theorem dominant_add_circuit {ν R : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) {ψ S : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R))
    (hS : Complex.CircuitMonodromy.IsLiftedSolution
      (fun _ => 0) (fun z => -potential ν ψ z) R S)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.CircuitMonodromy.logDomain R)
    (hdet : (Complex.CircuitMonodromy.fundamentalMatrix ![recessive ν ψ, S] w₀).det ≠ 0)
    {w : ℂ} (hw : w ∈ Complex.CircuitMonodromy.logDomain R) :
    S (w + 2 * Real.pi * I) = monodromyCoefficient ν ψ S w₀ * recessive ν ψ w -
      exp (-Real.pi * I * ν) * S w := by
  have hRs := recessive_isLiftedSolution hν hR hψ
  have hF : ∀ j, Complex.CircuitMonodromy.IsLiftedSolution (fun _ => 0)
      (fun z => -potential ν ψ z) R (![recessive ν ψ, S] j) := by
    intro j
    fin_cases j
    · exact hRs
    · exact hS
  have hact := Complex.CircuitMonodromy.fundamentalMatrix_add_period hR
    (fun _ _ => analyticAt_const) (analyticOnNhd_neg_potential hψ) hF hw₀ hdet
  set M := Complex.CircuitMonodromy.circuitMatrix ![recessive ν ψ, S] w₀
  set κ := exp ((1 + (ν : ℂ)) * Real.pi * I)
  have hRc (v : ℂ) : recessive ν ψ (v + 2 * Real.pi * I) = κ * recessive ν ψ v := by
    simpa using recessive_add_circuit ν ψ v 1
  have hRd : deriv (recessive ν ψ) (w₀ + 2 * Real.pi * I) =
      κ * deriv (recessive ν ψ) w₀ := by
    have h := congrArg (fun f => deriv f w₀)
      (funext hRc : (fun v => recessive ν ψ (v + 2 * Real.pi * I)) = _)
    simpa only [deriv_comp_add_const, deriv_const_mul_field'] using h
  have h0 := hact w₀ hw₀
  have e00 := congrArg (fun A => A 0 0) h0
  have e10 := congrArg (fun A => A 1 0) h0
  have e01 := congrArg (fun A => A 0 1) (hact w hw)
  simp only [Complex.CircuitMonodromy.fundamentalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply] at e00 e10 e01
  rw [hRc] at e00
  rw [hRd] at e10
  have hdet' : recessive ν ψ w₀ * deriv S w₀ - S w₀ * deriv (recessive ν ψ) w₀ ≠ 0 := by
    simpa [Complex.CircuitMonodromy.fundamentalMatrix, Matrix.det_fin_two] using hdet
  obtain ⟨hM10, hM00⟩ := circuitMatrix_first_column hdet' e00 e10
  have hdetF (v : ℂ) : (Complex.CircuitMonodromy.fundamentalMatrix ![recessive ν ψ, S] v).det =
      recessive ν ψ v * deriv S v - S v * deriv (recessive ν ψ) v := by
    simp [Complex.CircuitMonodromy.fundamentalMatrix, Matrix.det_fin_two]
  have hw₁ : w₀ + 2 * Real.pi * I ∈ Complex.CircuitMonodromy.logDomain R := by
    simpa only [Int.cast_one, mul_one] using
      (Complex.CircuitMonodromy.mem_logDomain_add_period 1).mpr hw₀
  have hW := liftedWronskian_eq_mul_exp hR hRs hS hw₀ hw₁
  rw [add_sub_cancel_left, exp_two_pi_mul_I, mul_one] at hW
  have hd := congrArg Matrix.det h0
  rw [Matrix.det_mul, hdetF, hdetF, hW, Matrix.det_fin_two, hM10, hM00] at hd
  have hκM : κ * M 1 1 = 1 := by
    have h := mul_left_cancel₀ hdet' (hd.symm.trans (mul_one _).symm)
    linear_combination h
  have hM11 : M 1 1 = -exp (-Real.pi * I * ν) :=
    mul_left_cancel₀ (exp_ne_zero _) (hκM.trans (exp_circuit_mul_neg_exp ν).symm)
  rw [e01, hM11, monodromyCoefficient_def]
  ring

/-- The Bessel-I comparison on the lower sheet and the Bessel-K comparisons on both
sheets above a positive point `y`, in terms of `J_ν(y)` and `Y_ν(y)`. Olver, Chapter 13, §4. -/
theorem comparison_values_at_log {ν y : ℝ} (hy : 0 < y) :
    comparisonRecessive ν ((2 * Real.log y : ℝ) - Real.pi * I) =
        -I * y * exp (-I * Real.pi * ν / 2) * besselJ ν y ∧
      comparisonDominant ν ((2 * Real.log y : ℝ) + Real.pi * I) =
        Real.pi * y / 2 * exp (-I * Real.pi * ν / 2) * (besselJ ν y - I * besselY ν y) ∧
      comparisonDominant ν ((2 * Real.log y : ℝ) - Real.pi * I) =
        Real.pi * y / 2 * exp (I * Real.pi * ν / 2) * (besselJ ν y + I * besselY ν y) := by
  have hslit : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  have hlog : ((Real.log y : ℝ) : ℂ) = log (y : ℂ) := (ofReal_log hy.le)
  have hJ := besselJOnLog_log (ν : ℂ) hslit
  have hY := besselYOnLog_log (ν : ℂ) hslit
  have hexp (s : ℂ) : exp ((Real.log y : ℂ) + s) = y * exp s := by
    rw [exp_add, hlog, exp_log (slitPlane_ne_zero hslit)]
  have hm : ((2 * Real.log y : ℝ) - Real.pi * I : ℂ) / 2 = Real.log y + -(I * Real.pi / 2) := by
    push_cast; ring
  have hp : ((2 * Real.log y : ℝ) + Real.pi * I : ℂ) / 2 = Real.log y + I * Real.pi / 2 := by
    push_cast; ring
  have hH1 := hankelH1OnLog_eq_besselKOnLog (ν : ℂ) (Real.log y)
  have hH2 := hankelH2OnLog_eq_besselKOnLog (ν : ℂ) (Real.log y)
  rw [hankelH1OnLog, hlog, hJ, hY] at hH1
  rw [hankelH2OnLog, hlog, hJ, hY] at hH2
  rw [← hlog] at hH1 hH2
  have hneg : exp (-I * Real.pi * ν / 2) = (exp (I * Real.pi * ν / 2))⁻¹ := by
    rw [← exp_neg]
    ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rw [comparisonRecessive, hm, besselIOnLog_eq_besselJOnLog, hexp,
      show (Real.log y : ℂ) + -(I * Real.pi / 2) + I * Real.pi / 2 = log (y : ℂ) by
        rw [hlog]; ring, hJ, exp_neg, show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring,
      exp_pi_div_two_mul_I]
    rw [inv_I]
    ring
  · rw [comparisonDominant, hp, hexp, show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring,
      exp_pi_div_two_mul_I]
    rw [show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring] at hH2
    set K := besselKOnLog ν (Real.log y + Real.pi / 2 * I)
    rw [hH2, hneg]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · rw [comparisonDominant, hm, hexp, ← sub_eq_add_neg, exp_neg,
      show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring, exp_pi_div_two_mul_I]
    rw [show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring] at hH1
    set K := besselKOnLog ν (Real.log y - Real.pi / 2 * I)
    rw [hH1, hneg]
    field_simp

/-- Evaluation at a positive Y_nu zero gives the exact error quotient, retaining
both boundary sheets and the necessary nonzero denominator. Olver §4. -/
theorem monodromyCoefficient_eq_besselY_zero_error_quotient
    {ν R y : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) (hy : 0 < y) (hyR : y ^ 2 < R)
    (hY : besselY ν y = 0) {ψ S : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R))
    (hS : Complex.CircuitMonodromy.IsLiftedSolution
      (fun _ => 0) (fun z => -potential ν ψ z) R S)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.CircuitMonodromy.logDomain R)
    (hdet : (Complex.CircuitMonodromy.fundamentalMatrix ![recessive ν ψ, S] w₀).det ≠ 0)
    (hden : 1 + recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I) ≠ 0) :
    monodromyCoefficient ν ψ S w₀ = Real.pi * I *
      (1 + (dominantError ν S ((2 * Real.log y : ℝ) + Real.pi * I) +
        dominantError ν S ((2 * Real.log y : ℝ) - Real.pi * I)) / 2) /
          (1 + recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I)) := by
  have hslit : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  have hJ : besselJ ν y ≠ 0 := by
    intro h
    have hW := wronskian_besselJ_besselY (ν : ℂ) hslit
    rw [h, hY] at hW
    have hne : (2 : ℂ) / (Real.pi * y) ≠ 0 := div_ne_zero two_ne_zero
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ofReal_ne_zero.mpr hy.ne'))
    exact hne (by rw [← hW]; ring)
  have hwm : ((2 * Real.log y : ℝ) - Real.pi * I : ℂ) ∈
      Complex.CircuitMonodromy.logDomain R := by
    have hl := Real.log_pow y 2
    push_cast at hl
    rw [Complex.CircuitMonodromy.mem_logDomain_iff, sub_re, ofReal_re, mul_re, I_re, I_im,
      ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero, sub_zero, ← hl,
      Real.exp_log (by positivity)]
    exact hyR
  have hcirc := dominant_add_circuit hν hR hψ hS hw₀ hdet hwm
  rw [show ((2 * Real.log y : ℝ) - Real.pi * I : ℂ) + 2 * Real.pi * I =
    (2 * Real.log y : ℝ) + Real.pi * I by ring] at hcirc
  obtain ⟨hRc, hKp, hKm⟩ := comparison_values_at_log (ν := ν) hy
  rw [hY, mul_zero, sub_zero] at hKp
  rw [hY, mul_zero, add_zero] at hKm
  simp only [recessiveError, dominantError, add_sub_cancel] at hden ⊢
  have hneg1 : exp (-I * Real.pi * ν / 2) = (exp (I * Real.pi * ν / 2))⁻¹ := by
    rw [← exp_neg]
    ring_nf
  have hneg2 : exp (-Real.pi * I * ν) = ((exp (I * Real.pi * ν / 2)) ^ 2)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    ring_nf
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [eq_div_iff hden, hcirc, hKp, hKm, hRc, hneg1, hneg2]
  rw [hRc, hneg1] at hden
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The exact circuit coefficient has a certified relative bound as soon as the
recessive error is below one. The comparison envelope/variation estimates for
each sheet may be substituted independently in this bound. Olver, Chapter 13,
§4, pp. 483–486. -/
theorem norm_monodromyCoefficient_div_pi_mul_I_sub_one_le
    {ν R y : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) (hy : 0 < y) (hyR : y ^ 2 < R)
    (hY : besselY ν y = 0) {ψ S : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R))
    (hS : Complex.CircuitMonodromy.IsLiftedSolution
      (fun _ => 0) (fun z => -potential ν ψ z) R S)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.CircuitMonodromy.logDomain R)
    (hdet : (Complex.CircuitMonodromy.fundamentalMatrix ![recessive ν ψ, S] w₀).det ≠ 0)
    (hsmall : ‖recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I)‖ < 1) :
    let η := recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I)
    let ε := (dominantError ν S ((2 * Real.log y : ℝ) + Real.pi * I) +
      dominantError ν S ((2 * Real.log y : ℝ) - Real.pi * I)) / 2
    ‖monodromyCoefficient ν ψ S w₀ / (Real.pi * I) - 1‖ ≤
      (‖ε‖ + ‖η‖) / (1 - ‖η‖) := by
  dsimp only
  have hden : 1 + recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I) ≠ 0 := by
    intro h
    have he : recessiveError ν ψ ((2 * Real.log y : ℝ) - Real.pi * I) = -1 := by
      linear_combination h
    rw [he, norm_neg, norm_one] at hsmall
    exact lt_irrefl _ hsmall
  rw [monodromyCoefficient_eq_besselY_zero_error_quotient hν hR hy hyR hY
    hψ hS hw₀ hdet hden]
  have hpi : (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hid (ε η : ℂ) : Real.pi * I * (1 + ε) / (1 + η) / (Real.pi * I) =
      (1 + ε) / (1 + η) := by
    field_simp
  rw [hid]
  exact norm_div_relativeError_sub_one_le hsmall

end DLMF.AsymptoticApproximations.SimplePoleConnection
