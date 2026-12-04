/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.ArgumentMaclaurin
import DLMF.EllipticIntegrals.MaclaurinExpansions
import DLMF.EllipticIntegrals.LogarithmicExpansions
import DLMF.EllipticIntegrals.SymmetricRelations.LegendreAndBulirsch
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Basic.ThetaShifts
import DLMF.JacobiElliptic.QuarterPeriods
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.Theta.Products.InfiniteProducts
import DLMF.Theta.Basic.Series

/-!
# Maclaurin series of Jacobi elliptic functions in the modulus

DLMF §22.10(ii). The logarithmic expansion of the complete elliptic integral
gives an analytic lift of the nome in the squared modulus. The cosine and sine
theta series converge normally for the lifted argument near zero. The first
coefficients of their quotients give the small-modulus formulas, and Jacobi's
imaginary transformation gives the expansions near zero complementary modulus.

DLMF §22.10(i), the argument expansions, is re-exported from
`DLMF.JacobiElliptic.ArgumentMaclaurin`.
-/

public noncomputable section

open Complex Asymptotics Filter DLMF.Elliptic DLMF.EllipticIntegrals DLMF.Hypergeometric DLMF.Theta
open scoped Real NNReal ENNReal Topology

namespace DLMF.JacobiElliptic

/-- The common power series coefficient of the regular and logarithmic integrals. -/
private def completeEllipticKCoeff (n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval (1 / 2 : ℂ)) ^ 2 / (n.factorial : ℂ) ^ 2

/-- The ascending Pochhammer factors are bounded by those of the factorial. -/
private lemma norm_completeEllipticKCoeff_le (n : ℕ) : ‖completeEllipticKCoeff n‖ ≤ 1 := by
  dsimp only [completeEllipticKCoeff]
  have h := Complex.norm_ascPochhammer_eval_le_ascPochhammer (1 / 2 : ℂ) n
    (B := 1) (by norm_num)
  rw [ascPochhammer_eval_one] at h
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- The regular coefficients are absolutely summable on every smaller disk. -/
private lemma summable_completeEllipticKCoeff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n => ‖completeEllipticKCoeff n‖ * r ^ n) :=
  (summable_geometric_of_lt_one hr hr').of_nonneg_of_le (fun _ => by positivity) fun n =>
    mul_le_of_le_one_left (pow_nonneg hr n) (norm_completeEllipticKCoeff_le n)

/-- The logarithmic coefficient grows at most linearly, so the regular part is summable. -/
private lemma summable_completeEllipticKCoeff_log {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n => ‖completeEllipticKCoeff n * completeEllipticLogCoefficient n‖ * r ^ n) := by
  have hn := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr')
  have hmaj : Summable (fun n : ℕ => (‖completeEllipticLogCoefficient 0‖ + 2 * n) * r ^ n) := by
    convert ((summable_geometric_of_lt_one hr hr').mul_left ‖completeEllipticLogCoefficient 0‖).add
      (hn.mul_left 2) using 1
    funext n
    simp only [pow_one]
    ring
  refine hmaj.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [norm_mul]
  gcongr
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_completeEllipticKCoeff_le n)).trans
    (norm_completeEllipticLogCoefficient_le n)

/-- The first complete integral divided by π/2, in the squared modulus. -/
private def normalizedK (m : ℂ) : ℂ := ∑' n, completeEllipticKCoeff n * m ^ n

/-- The holomorphic part of the complementary integral on the slit unit disk. -/
private def regularKPrime (m : ℂ) : ℂ :=
  ∑' n, (completeEllipticKCoeff n * completeEllipticLogCoefficient n) * m ^ n

/-- The constant coefficient of the regular complete integral. -/
private lemma normalizedK_zero : normalizedK 0 = 1 := by
  rw [normalizedK, tsum_eq_single 0]
  · simp [completeEllipticKCoeff]
  · intro n hn
    simp [zero_pow hn]

/-- Digamma at 1 and 1/2 gives the constant term of the complementary integral. -/
private lemma regularKPrime_zero : regularKPrime 0 = 2 * log 2 := by
  rw [regularKPrime, tsum_eq_single 0]
  · simp [completeEllipticKCoeff, completeEllipticLogCoefficient_zero]
  · intro n hn
    simp [zero_pow hn]

/-- The power series representation of the normalized first complete integral. -/
private lemma normalizedK_series :
    HasFPowerSeriesAt normalizedK (FormalMultilinearSeries.ofScalars ℂ completeEllipticKCoeff) 0 :=
  (FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
    (a := completeEllipticKCoeff) zero_lt_one (fun _ =>
      summable_completeEllipticKCoeff)).hasFPowerSeriesAt

/-- The first Pochhammer coefficient gives the derivative of the normalized integral. -/
private lemma hasDerivAt_normalizedK : HasDerivAt normalizedK (1 / 4) 0 := by
  convert normalizedK_series.hasDerivAt using 1
  norm_num [FormalMultilinearSeries.ofScalars_apply_eq, completeEllipticKCoeff,
    ascPochhammer_succ_eval]

/-- The regular part of the complementary integral is analytic at the origin. -/
private lemma analyticAt_regularKPrime : AnalyticAt ℂ regularKPrime 0 :=
  FormalMultilinearSeries.analyticOnNhd_tsum_mul_pow_of_summable_norm _ (fun _ =>
    summable_completeEllipticKCoeff_log) 0 (Metric.mem_ball_self zero_lt_one)

/-- The classical series for the complete integral, grouped in powers of the squared modulus. -/
private lemma eq_normalizedK {k : ℂ} (hk : ‖k‖ < 1) :
    completeEllipticK k = (π / 2 : ℂ) * normalizedK (k ^ 2) := by
  rw [← (completeEllipticK_hasSum hk).1.tsum_eq, normalizedK, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [completeEllipticKCoeff, pochhammer, pow_mul]
  ring

/-- The logarithmic complementary integral splits into its logarithmic and regular parts. -/
private lemma eq_regularKPrime {k : ℂ} (hslit : k ^ 2 ∈ slitPlane) (hk : ‖k‖ < 1) :
    completeEllipticKPrime k =
      -(1 / 2 : ℂ) * log (k ^ 2) * normalizedK (k ^ 2) + regularKPrime (k ^ 2) := by
  have hnorm : ‖k ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg k) hk (by decide)
  rw [← completeEllipticK_jacobiComodulus_eq_completeEllipticKPrime,
    completeEllipticK_eq_symmetricEllipticRF', jacobiComodulus_sq, sub_sub_cancel]
  let m := k ^ 2
  have hA : Summable (fun n => completeEllipticKCoeff n * m ^ n) :=
    (summable_completeEllipticKCoeff (norm_nonneg _) hnorm).of_norm_bounded
      (f := fun n => completeEllipticKCoeff n * m ^ n) (fun n => by rw [norm_mul, norm_pow])
  have hB : Summable (fun n =>
      (completeEllipticKCoeff n * completeEllipticLogCoefficient n) * m ^ n) :=
    (summable_completeEllipticKCoeff_log (norm_nonneg _) hnorm).of_norm_bounded
      (f := fun n => (completeEllipticKCoeff n * completeEllipticLogCoefficient n) * m ^ n)
      (fun n => by rw [norm_mul _ (m ^ _), norm_pow])
  exact ((hA.hasSum.mul_left (-(1 / 2 : ℂ) * log m)).add hB.hasSum).unique
    ((symmetricEllipticRF_zero_hasSum_log hslit hnorm).congr_fun fun n => by
      simp only [completeEllipticKCoeff, m]
      ring) |>.symm

/-- The nome extends holomorphically as a function of the squared modulus at zero. -/
private def nomeLift (m : ℂ) : ℂ :=
  m * cexp (-2 * regularKPrime m / normalizedK m)

/-- The factor of the squared modulus gives the zero of the nome. -/
private lemma nomeLift_zero : nomeLift 0 = 0 := by simp [nomeLift]

/-- The regular part of the complementary integral gives the coefficient 1/16. -/
private lemma hasDerivAt_nomeLift : HasDerivAt nomeLift (1 / 16) 0 := by
  have hK := normalizedK_series.analyticAt
  have h : AnalyticAt ℂ (fun m => cexp (-2 * regularKPrime m / normalizedK m)) 0 :=
    ((analyticAt_const.mul analyticAt_regularKPrime).div hK
    (by simp [normalizedK_zero] : normalizedK 0 ≠ 0)).cexp
  have hD := (hasDerivAt_id (0 : ℂ)).mul h.differentiableAt.hasDerivAt
  convert hD using 1
  · rfl
  change (1 / 16 : ℂ) = 1 * cexp (-2 * regularKPrime 0 / normalizedK 0) + 0 * _
  simp only [one_mul, zero_mul, add_zero, regularKPrime_zero, normalizedK_zero, div_one]
  have he : cexp (4 * log 2) = (2 : ℂ) ^ 4 := by
    simpa [exp_log (by norm_num : (2 : ℂ) ≠ 0)] using exp_nat_mul (log 2) 4
  rw [show -(2 : ℂ) * (2 * log 2) = -(4 * log 2) by ring, exp_neg, he]
  norm_num

/-- The logarithm has canceled, leaving an analytic nome. -/
private lemma analyticAt_nomeLift : AnalyticAt ℂ nomeLift 0 :=
  analyticAt_id.mul (((analyticAt_const.mul analyticAt_regularKPrime).div
    normalizedK_series.analyticAt (by simp [normalizedK_zero])).cexp)

/-- The nome given by the elliptic integrals agrees with its analytic lift near zero. -/
private lemma eventually_nome_eq_nomeLift :
    (fun k => jacobiNome k) =ᶠ[𝓝[jacobiModulusDomain] 0] fun k => nomeLift (k ^ 2) := by
  have hball : ∀ᶠ k : ℂ in 𝓝[jacobiModulusDomain] 0, ‖k‖ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_norm.continuousAt (x := (0 : ℂ))).eventually_lt continuousAt_const (by simp))
  have hK0 : ContinuousAt (fun k : ℂ => normalizedK (k ^ 2)) 0 := by
    apply ContinuousAt.comp_of_eq normalizedK_series.analyticAt.continuousAt
    · fun_prop
    · simp
  have hK : ∀ᶠ k : ℂ in 𝓝[jacobiModulusDomain] 0, normalizedK (k ^ 2) ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (hK0.eventually_ne (by simp [normalizedK_zero]))
  filter_upwards [hball, hK, self_mem_nhdsWithin] with k hk hkn hd
  have hs : k ^ 2 ∈ slitPlane := by
    rcases sq_im_ne_zero_or_mem_Ioo_of_mem_jacobiModulusDomain hd with h | ⟨_, h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  rw [jacobiNome_def, eq_normalizedK hk, eq_regularKPrime hs hk, nomeLift]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : -(π * (-(1 / 2 : ℂ) * log (k ^ 2) * normalizedK (k ^ 2) + regularKPrime (k ^ 2)) /
        ((π / 2 : ℂ) * normalizedK (k ^ 2))) =
      log (k ^ 2) + (-2 * regularKPrime (k ^ 2) / normalizedK (k ^ 2)) := by
    field_simp [hπ, hkn]
    ring
  rw [he, exp_add, exp_log (slitPlane_ne_zero hs)]

/-- The theta argument in the square of the modulus. -/
private def thetaArgumentLift (z m : ℂ) : ℂ := z / normalizedK m

/-- At zero modulus the normalized argument has its original value. -/
private lemma thetaArgumentLift_zero (z : ℂ) : thetaArgumentLift z 0 = z :=
  by simp [thetaArgumentLift, normalizedK_zero]

/-- The normalized complete integral has nonzero constant coefficient. -/
private lemma analyticAt_thetaArgumentLift (z : ℂ) : AnalyticAt ℂ (thetaArgumentLift z) 0 :=
  analyticAt_const.div normalizedK_series.analyticAt (by simp [normalizedK_zero])

/-- The first coefficient of the theta argument follows by the quotient rule. -/
private lemma hasDerivAt_thetaArgumentLift (z : ℂ) :
    HasDerivAt (thetaArgumentLift z) (-z / 4) 0 := by
  have h := (hasDerivAt_const (0 : ℂ) z).div hasDerivAt_normalizedK
    (by simp [normalizedK_zero])
  change HasDerivAt (fun m => z / normalizedK m) _ _
  exact h.congr_deriv (by simp [normalizedK_zero, div_eq_mul_inv])

/-- The theta argument of the modulus representation agrees with its analytic lift. -/
private lemma eventually_thetaArgument_eq_lift (z : ℂ) :
    (fun k => jacobiThetaArgument z k) =ᶠ[𝓝[jacobiModulusDomain] 0]
      fun k => thetaArgumentLift z (k ^ 2) := by
  have hball : ∀ᶠ k : ℂ in 𝓝[jacobiModulusDomain] 0, ‖k‖ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp))
  filter_upwards [hball] with k hk
  rw [jacobiThetaArgument_def, eq_normalizedK hk, thetaArgumentLift]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2 : ℂ) * (π / 2 * normalizedK (k ^ 2)) = π * normalizedK (k ^ 2) by ring]
  exact mul_div_mul_left _ _ hπ

/-- The bound for the sine also bounds the cosine by a real translation. -/
private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  rw [← sin_add_pi_div_two, show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by simp]
  simpa only [add_im, ofReal_im, add_zero] using
    DLMF.Theta.norm_sin_le_real_exp_abs_im (z + (↑(π / 2 : ℝ) : ℂ))

/-- A Fourier term of a theta series written in the squared modulus. -/
private def thetaTerm (c : ℕ → ℂ) (e b : ℕ → ℕ) (g v : ℂ → ℂ) (n : ℕ) (m : ℂ) : ℂ :=
  c n * (nomeLift m ^ (e n) * g ((b n : ℂ) * v m))

/-- A theta series with the nome and argument lifted to the squared modulus is analytic near
zero. Its first derivative can be computed term by term there. -/
private lemma thetaTerm_analytic_tsum
    {c : ℕ → ℂ} {e b : ℕ → ℕ} {g v : ℂ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 2) (he : ∀ n, n ≤ e n) (hb : ∀ n, b n ≤ 2 * n + 1)
    (hg : Differentiable ℂ g) (hg_norm : ∀ u, ‖g u‖ ≤ Real.exp |u.im|)
    (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun m => ∑' n, thetaTerm c e b g v n m) 0 ∧
      HasSum (fun n => deriv (thetaTerm c e b g v n) 0)
        (deriv (fun m => ∑' n, thetaTerm c e b g v n m) 0) := by
  let M := |(v 0).im| + 1
  let r := Real.exp (-(2 * M + 1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrv : ∀ᶠ m : ℂ in 𝓝 0, ‖nomeLift m‖ < r :=
    analyticAt_nomeLift.continuousAt.norm.eventually_lt continuousAt_const
      (by simp only [nomeLift_zero, norm_zero]; exact Real.exp_pos _)
  have hvm : ContinuousAt (fun m => |(v m).im|) 0 :=
    continuous_abs.continuousAt.comp (continuous_im.continuousAt.comp hv.continuousAt)
  have hMv : ∀ᶠ m : ℂ in 𝓝 0, |(v m).im| < M :=
    hvm.eventually_lt continuousAt_const (by simp [M])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (analyticAt_nomeLift.eventually_analyticAt.and (hv.eventually_analyticAt.and (hrv.and hMv)))
  have hdiff : ∀ n, DifferentiableOn ℂ (thetaTerm c e b g v n) (Metric.ball 0 ε) := by
    intro n m hm
    obtain ⟨hq, hv', _, _⟩ := hball hm
    have h := ((hq.differentiableAt.pow (e n)).mul
      ((hg _).comp m (hv'.differentiableAt.const_mul (b n : ℂ)))).const_mul (c n)
    exact h.differentiableWithinAt
  have hsum : Summable (fun n : ℕ => 2 * Real.exp M * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hbound : ∀ n m, m ∈ Metric.ball 0 ε →
      ‖thetaTerm c e b g v n m‖ ≤ 2 * Real.exp M * Real.exp (-1) ^ n := by
    intro n m hm
    obtain ⟨_, _, hqn, hvn⟩ := hball hm
    have hg' : ‖g ((b n : ℂ) * v m)‖ ≤ Real.exp ((2 * n + 1) * M) := by
      refine (hg_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_im, natCast_re, natCast_im, zero_mul, add_zero, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      gcongr
      exact_mod_cast hb n
    have hq' : ‖nomeLift m‖ ^ (e n) ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg _) hqn.le _).trans
        (pow_le_pow_of_le_one (Real.exp_pos _).le hr.le (he n))
    calc
      ‖thetaTerm c e b g v n m‖ ≤ 2 * r ^ n * Real.exp ((2 * n + 1) * M) := by
        simp only [thetaTerm, norm_mul, norm_pow, mul_assoc]
        gcongr
        exact hc n
      _ = 2 * Real.exp M * Real.exp (-1) ^ n := by
        rw [show 2 * r ^ n * Real.exp ((2 * n + 1) * M) =
          2 * (r ^ n * Real.exp ((2 * n + 1) * M)) by ring]
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
          show (n : ℝ) * -(2 * M + 1) + (2 * n + 1) * M = M + n * (-1) by ring,
          Real.exp_add, mul_assoc]
  have hz : (0 : ℂ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  refine ⟨?_, hasSum_deriv_of_summable_norm hsum hdiff Metric.isOpen_ball hbound hz⟩
  exact (differentiableOn_tsum_of_summable_norm hsum hdiff Metric.isOpen_ball hbound).analyticAt
    (Metric.ball_mem_nhds _ hε)

/-- The derivative of any individual theta Fourier term in the squared modulus. -/
private lemma hasDerivAt_thetaTerm {c : ℕ → ℂ} {e b : ℕ → ℕ} {g g' : ℂ → ℂ}
    {v : ℂ → ℂ} {d : ℂ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hv : HasDerivAt v d 0) (n : ℕ) :
    HasDerivAt (thetaTerm c e b g v n)
      (c n * ((e n : ℂ) * 0 ^ (e n - 1) * (1 / 16) * g ((b n : ℂ) * v 0) +
        0 ^ (e n) * (g' ((b n : ℂ) * v 0) * ((b n : ℂ) * d)))) 0 := by
  have hm : HasDerivAt (fun m => (b n : ℂ) * v m) ((b n : ℂ) * d) 0 :=
    hv.const_mul (b n : ℂ)
  have ht := (hg ((b n : ℂ) * v 0)).comp (0 : ℂ) hm
  have h := ((hasDerivAt_nomeLift.pow (e n)).mul ht).const_mul (c n)
  unfold thetaTerm
  simpa only [nomeLift_zero, Pi.pow_apply, mul_assoc, Pi.mul_apply, Function.comp_apply] using h

/-- The weights on the constant and nonconstant cosine terms of theta 3 and theta 4. -/
private def evenThetaWeight (s : ℂ) (n : ℕ) : ℂ := if n = 0 then 1 else 2 * s ^ n

/-- The integer-exponent cosine series for theta 3 and theta 4. -/
private def evenThetaLift (s : ℂ) (v : ℂ → ℂ) (m : ℂ) : ℂ :=
  ∑' n, thetaTerm (evenThetaWeight s) (fun n => n ^ 2) (fun n => 2 * n) cos v n m

/-- The theta 1 and theta 2 series after taking out the common factor `2 exp (iπτ/4)`. -/
private def halfThetaLift (s : ℂ) (g v : ℂ → ℂ) (m : ℂ) : ℂ :=
  ∑' n, thetaTerm (fun n => s ^ n) (fun n => n * (n + 1)) (fun n => 2 * n + 1) g v n m

/-- The zeroth term of the integer-exponent theta series is one. -/
private lemma evenThetaLift_zero (s : ℂ) (v : ℂ → ℂ) : evenThetaLift s v 0 = 1 := by
  rw [evenThetaLift, tsum_eq_single 0]
  · simp [thetaTerm, evenThetaWeight]
  · intro n hn
    simp [thetaTerm, nomeLift_zero, hn]

/-- The zeroth term after normalizing theta 1 or theta 2 is the trigonometric factor. -/
private lemma halfThetaLift_zero (s : ℂ) (g v : ℂ → ℂ) : halfThetaLift s g v 0 = g (v 0) := by
  rw [halfThetaLift, tsum_eq_single 0]
  · simp [thetaTerm]
  · intro n hn
    simp [thetaTerm, nomeLift_zero, hn]

/-- Only the term of nome degree one contributes to the first derivative. -/
private lemma evenThetaLift_first {s : ℂ} (hs : ‖s‖ = 1) {v : ℂ → ℂ} {d : ℂ}
    (hv : AnalyticAt ℂ v 0) (hd : HasDerivAt v d 0) :
    AnalyticAt ℂ (evenThetaLift s v) 0 ∧
      HasDerivAt (evenThetaLift s v) (s / 8 * cos (2 * v 0)) 0 := by
  have hc : ∀ n, ‖evenThetaWeight s n‖ ≤ 2 := by
    intro n
    by_cases hn : n = 0 <;> simp [evenThetaWeight, hn, norm_pow, hs]
  have h := thetaTerm_analytic_tsum (v := v) (e := fun n => n ^ 2) (b := fun n => 2 * n)
    hc (by intro n; nlinarith) (by omega) differentiable_cos norm_cos_le_exp_abs_im hv
  refine ⟨h.1, h.1.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  rw [← h.2.tsum_eq]
  rw [tsum_eq_single 1]
  · rw [(hasDerivAt_thetaTerm hasDerivAt_cos hd (n := 1)).deriv]
    norm_num [evenThetaWeight]
    ring
  · intro n hn
    rw [(hasDerivAt_thetaTerm hasDerivAt_cos hd n).deriv]
    by_cases hz : n = 0
    · simp [hz]
    · have hge : 2 ≤ n := by omega
      have hp : n ^ 2 - 1 ≠ 0 := by
        have : 4 ≤ n ^ 2 := by nlinarith
        omega
      simp [zero_pow hp, zero_pow (pow_ne_zero 2 hz)]

/-- After normalization every term but the zeroth has at least two powers of the nome. -/
private lemma halfThetaLift_first {s : ℂ} (hs : ‖s‖ = 1) {g g' v : ℂ → ℂ} {d : ℂ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg_norm : ∀ u, ‖g u‖ ≤ Real.exp |u.im|)
    (hv : AnalyticAt ℂ v 0) (hd : HasDerivAt v d 0) :
    AnalyticAt ℂ (halfThetaLift s g v) 0 ∧ HasDerivAt (halfThetaLift s g v) (g' (v 0) * d) 0 := by
  have h := thetaTerm_analytic_tsum (c := fun n => s ^ n) (v := v)
    (e := fun n => n * (n + 1)) (b := fun n => 2 * n + 1)
    (by intro n; simp [norm_pow, hs]) (by intro n; nlinarith) (by omega)
    (fun u => (hg u).differentiableAt) hg_norm hv
  refine ⟨h.1, h.1.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  rw [← h.2.tsum_eq]
  rw [tsum_eq_single 0]
  · rw [(hasDerivAt_thetaTerm hg hd (n := 0)).deriv]
    simp
  · intro n hn
    rw [(hasDerivAt_thetaTerm hg hd n).deriv]
    have hp : n * (n + 1) - 1 ≠ 0 := by
      have hpos : 1 ≤ n := by omega
      have : 2 ≤ n * (n + 1) := by nlinarith
      omega
    simp [zero_pow hp, zero_pow (Nat.mul_ne_zero hn (Nat.succ_ne_zero n))]

/-- The factor extracted from each term of theta 1 and theta 2 when writing a power of the nome. -/
private def halfThetaFactor (τ : ℂ) : ℂ := 2 * cexp (π * I * τ / 4)

/-- The common factor of theta 1 and theta 2 is nonzero. -/
private lemma halfThetaFactor_ne_zero (τ : ℂ) : halfThetaFactor τ ≠ 0 :=
  mul_ne_zero (by norm_num) (exp_ne_zero _)

/-- Removing the common factor leaves a nonnegative integer power of the nome. -/
private lemma theta_exp_half (τ : ℂ) (n : ℕ) :
    2 * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) =
      halfThetaFactor τ * cexp (π * I * τ) ^ (n * (n + 1)) := by
  rw [halfThetaFactor, ← exp_nat_mul, mul_assoc (2 : ℂ), ← exp_add]
  congr 2
  push_cast
  ring

/-- The theta 1 and theta 2 series in the lifted argument, with the common factor restored. -/
private lemma eq_halfThetaLift {m τ : ℂ} (hτ : 0 < τ.im)
    (hq : cexp (π * I * τ) = nomeLift m) (v : ℂ → ℂ) :
    jacobiThetaOneTau (v m) τ = halfThetaFactor τ * halfThetaLift (-1) sin v m ∧
      jacobiThetaTwoTau (v m) τ = halfThetaFactor τ * halfThetaLift 1 cos v m := by
  constructor
  · rw [halfThetaLift, ← tsum_mul_left]
    exact ((jacobiThetaOneTau_hasSum_sin (v m) hτ).congr_fun fun n => by
      rw [thetaTerm, show 2 * (-1 : ℂ) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) =
        (-1 : ℂ) ^ n * (2 * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2)) by ring,
        theta_exp_half, hq]
      push_cast
      ring).tsum_eq.symm
  · rw [halfThetaLift, ← tsum_mul_left]
    exact ((jacobiThetaTwoTau_hasSum_cos (v m) hτ).congr_fun fun n => by
      rw [thetaTerm, theta_exp_half, hq, one_pow, one_mul]
      push_cast
      ring).tsum_eq.symm

/-- The cosine theta series in integer powers of the lifted nome. -/
private lemma eq_evenThetaLift {m τ : ℂ} (hτ : 0 < τ.im)
    (hq : cexp (π * I * τ) = nomeLift m) (v : ℂ → ℂ) :
    jacobiThetaThreeTau (v m) τ = evenThetaLift 1 v m ∧
      jacobiThetaFourTau (v m) τ = evenThetaLift (-1) v m := by
  have he (n : ℕ) :
      cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) = nomeLift m ^ (n + 1) ^ 2 := by
    rw [← hq, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : HasSum
      (fun n => thetaTerm (evenThetaWeight 1) (fun n => n ^ 2) (fun n => 2 * n) cos v n m)
      (jacobiThetaThreeTau (v m) τ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, thetaTerm, evenThetaWeight, Nat.succ_ne_zero, ↓reduceIte,
      one_pow, mul_one, Nat.cast_zero, mul_zero, zero_mul, cos_zero, one_mul]
    exact (jacobiThetaThreeTau_hasSum_cos (v m) hτ).congr_fun fun n => by
      rw [he n]
      push_cast
      ring
  have h4 : HasSum
      (fun n => thetaTerm (evenThetaWeight (-1)) (fun n => n ^ 2) (fun n => 2 * n) cos v n m)
      (jacobiThetaFourTau (v m) τ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, thetaTerm, evenThetaWeight, Nat.succ_ne_zero, ↓reduceIte,
      zero_pow (by decide : (2 : ℕ) ≠ 0), pow_zero, Nat.cast_zero, mul_zero, zero_mul,
      cos_zero, mul_one]
    exact (jacobiThetaFourTau_hasSum_cos (v m) hτ).congr_fun fun n => by
      rw [he n]
      push_cast
      ring
  exact ⟨h3.tsum_eq.symm, h4.tsum_eq.symm⟩

/-- The theta quotient defining the lifted Jacobi sine. -/
private def snLift (z m : ℂ) : ℂ :=
  evenThetaLift 1 (fun _ => 0) m / halfThetaLift 1 cos (fun _ => 0) m *
    halfThetaLift (-1) sin (thetaArgumentLift z) m / evenThetaLift (-1) (thetaArgumentLift z) m

/-- The theta quotient defining the lifted Jacobi cosine. -/
private def cnLift (z m : ℂ) : ℂ :=
  halfThetaLift 1 cos (thetaArgumentLift z) m / halfThetaLift 1 cos (fun _ => 0) m *
    evenThetaLift (-1) (fun _ => 0) m / evenThetaLift (-1) (thetaArgumentLift z) m

/-- The theta quotient defining the lifted Jacobi delta amplitude. -/
private def dnLift (z m : ℂ) : ℂ :=
  evenThetaLift 1 (thetaArgumentLift z) m / evenThetaLift 1 (fun _ => 0) m *
    evenThetaLift (-1) (fun _ => 0) m / evenThetaLift (-1) (thetaArgumentLift z) m

/-- The zero-modulus value of the lifted Jacobi sine. -/
private lemma snLift_zero (z : ℂ) : snLift z 0 = sin z := by
  simp [snLift, evenThetaLift_zero, halfThetaLift_zero, thetaArgumentLift_zero]

/-- The zero-modulus value of the lifted Jacobi cosine. -/
private lemma cnLift_zero (z : ℂ) : cnLift z 0 = cos z := by
  simp [cnLift, evenThetaLift_zero, halfThetaLift_zero, thetaArgumentLift_zero]

/-- The zero-modulus value of the lifted Jacobi delta amplitude. -/
private lemma dnLift_zero (z : ℂ) : dnLift z 0 = 1 := by
  simp [dnLift, evenThetaLift_zero]

/-- The first modulus coefficients follow from the first jets of the theta quotients. -/
private lemma jacobiLifts_first (z : ℂ) :
    (AnalyticAt ℂ (snLift z) 0 ∧
      HasDerivAt (snLift z) (-(z - sin z * cos z) * cos z / 4) 0) ∧
    (AnalyticAt ℂ (cnLift z) 0 ∧
      HasDerivAt (cnLift z) ((z - sin z * cos z) * sin z / 4) 0) ∧
    (AnalyticAt ℂ (dnLift z) 0 ∧
      HasDerivAt (dnLift z) (-(sin z ^ 2) / 2) 0) := by
  let v := thetaArgumentLift z
  have hva : AnalyticAt ℂ v 0 := analyticAt_thetaArgumentLift z
  have hvd : HasDerivAt v (-z / 4) 0 := hasDerivAt_thetaArgumentLift z
  have h0a : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0 := analyticAt_const
  have h0d := hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have h1 := halfThetaLift_first (s := -1) (by simp) hasDerivAt_sin
    norm_sin_le_real_exp_abs_im hva hvd
  have h2 := halfThetaLift_first (s := 1) (by simp) hasDerivAt_cos norm_cos_le_exp_abs_im hva hvd
  have h20 := halfThetaLift_first (s := 1) (by simp) hasDerivAt_cos norm_cos_le_exp_abs_im h0a h0d
  have h3 := evenThetaLift_first (s := 1) (by simp) hva hvd
  have h30 := evenThetaLift_first (s := 1) (by simp) h0a h0d
  have h4 := evenThetaLift_first (s := -1) (by simp) hva hvd
  have h40 := evenThetaLift_first (s := -1) (by simp) h0a h0d
  have n20 : halfThetaLift 1 cos (fun _ => 0) 0 ≠ 0 := by simp [halfThetaLift_zero]
  have n30 : evenThetaLift 1 (fun _ => 0) 0 ≠ 0 := by simp [evenThetaLift_zero]
  have n4 : evenThetaLift (-1) v 0 ≠ 0 := by simp [evenThetaLift_zero]
  refine ⟨⟨(((h30.1.div h20.1 n20).mul h1.1).div h4.1 n4), ?_⟩,
    ⟨(((h2.1.div h20.1 n20).mul h40.1).div h4.1 n4), ?_⟩,
    ⟨(((h3.1.div h30.1 n30).mul h40.1).div h4.1 n4), ?_⟩⟩
  · have h := ((h30.2.div h20.2 n20).mul h1.2).div h4.2 n4
    apply h.congr_deriv
    simp [halfThetaLift_zero, evenThetaLift_zero, v, thetaArgumentLift_zero, cos_two_mul]
    ring
  · have h := ((h2.2.div h20.2 n20).mul h40.2).div h4.2 n4
    apply h.congr_deriv
    simp [halfThetaLift_zero, evenThetaLift_zero, v, thetaArgumentLift_zero, cos_two_mul_eq_one_sub]
    ring
  · have h := ((h3.2.div h30.2 n30).mul h40.2).div h4.2 n4
    apply h.congr_deriv
    simp [evenThetaLift_zero, v, thetaArgumentLift_zero, cos_two_mul_eq_one_sub]
    ring

/-- The squared modulus tends to zero within the modulus domain. -/
private lemma tendsto_sq_modulus_zero :
    Tendsto (fun k : ℂ => k ^ 2) (𝓝[jacobiModulusDomain] 0) (𝓝 0) := by
  have h : ContinuousAt (fun k : ℂ => k ^ 2) 0 := by fun_prop
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

/-- Near zero modulus the theta quotients are regular and agree with the analytic lifts. -/
private lemma eventually_jacobi_eq_lifts (z : ℂ) :
    ∀ᶠ k in 𝓝[jacobiModulusDomain] 0,
    jacobiSn z k = snLift z (k ^ 2) ∧ jacobiCn z k = cnLift z (k ^ 2) ∧
      jacobiDn z k = dnLift z (k ^ 2) ∧ IsJacobiRegular .n z k := by
  let v := thetaArgumentLift z
  have h4a := (evenThetaLift_first (s := -1) (by simp) (analyticAt_thetaArgumentLift z)
    (hasDerivAt_thetaArgumentLift z)).1
  have h4z : ∀ᶠ k in 𝓝[jacobiModulusDomain] 0, evenThetaLift (-1) v (k ^ 2) ≠ 0 :=
    tendsto_sq_modulus_zero.eventually
      (h4a.continuousAt.eventually_ne (by simp [evenThetaLift_zero]))
  filter_upwards [eventually_nome_eq_nomeLift, eventually_thetaArgument_eq_lift z,
    h4z, self_mem_nhdsWithin] with k hq hv h4 hk
  let τ := jacobiTau k
  have hτ : 0 < τ.im := jacobiTau_im_pos hk
  have hqe : cexp (π * I * τ) = nomeLift (k ^ 2) := (jacobiNome_eq_exp_tau k).symm.trans hq
  obtain ⟨e1, e2⟩ := eq_halfThetaLift hτ hqe v
  obtain ⟨_, e20⟩ := eq_halfThetaLift hτ hqe (fun _ => 0)
  obtain ⟨e3, e4⟩ := eq_evenThetaLift hτ hqe v
  obtain ⟨e30, e40⟩ := eq_evenThetaLift hτ hqe (fun _ => 0)
  have hθ20 : jacobiThetaTwoTau 0 τ ≠ 0 := jacobiThetaTwoTau_zero_ne_zero hτ
  have hθ30 : jacobiThetaThreeTau 0 τ ≠ 0 := jacobiThetaThreeTau_zero_ne_zero hτ
  have hθ40 : jacobiThetaFourTau 0 τ ≠ 0 := jacobiThetaFourTau_zero_ne_zero hτ
  have h20 := right_ne_zero_of_mul (e20 ▸ hθ20)
  have h30 := e30 ▸ hθ30
  have h40 := e40 ▸ hθ40
  change jacobiThetaArgument z k = v (k ^ 2) at hv
  dsimp only [v] at e1 e2 e3 e4 hv h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jacobiSn, jacobiPQ, jacobiGlaisher, reduceCtorEq, ↓reduceIte,
      jacobiLetterTheta, hv, show jacobiTau k = τ from rfl, e1, e20, e30, e40, e4, snLift]
    field_simp [halfThetaFactor_ne_zero τ, h20, h30, h40, h4]
  · simp only [jacobiCn, jacobiPQ, jacobiGlaisher, reduceCtorEq, ↓reduceIte,
      jacobiLetterTheta, hv, show jacobiTau k = τ from rfl, e2, e20, e40, e4, cnLift]
    field_simp [halfThetaFactor_ne_zero τ, h20, h40, h4]
  · simp only [jacobiDn, jacobiPQ, jacobiGlaisher, reduceCtorEq, ↓reduceIte,
      jacobiLetterTheta, hv, show jacobiTau k = τ from rfl, e3, e30, e40, e4, dnLift]
    field_simp [h30, h40, h4]
  · simp only [IsJacobiRegular, jacobiLetterTheta, hv, show jacobiTau k = τ from rfl, e4, e40]
    exact div_ne_zero h4 h40

/-- The order-two error bound for the linear Taylor polynomial of an analytic lift. -/
private lemma analyticAt_sub_affine_isBigO {f : ℂ → ℂ} {a d : ℂ}
    (ha : AnalyticAt ℂ f 0) (hd : HasDerivAt f d 0) (h0 : f 0 = a) :
    (fun m => f m - (a + d * m)) =O[𝓝 0] fun m => m ^ 2 := by
  obtain ⟨p, hp⟩ := ha
  have hp0 : p.coeff 0 = a := (hp.coeff_zero _).trans h0
  have hp1 : p.coeff 1 = d := hp.hasDerivAt.unique hd
  rw [← isBigO_norm_right]
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff, hp0, hp1, smul_eq_mul, norm_pow,
    mul_comm] using hp.isBigO_sub_partialSum_pow 2

/-- The principal complementary modulus stays within the modulus domain. -/
private lemma tendsto_comodulus_within_zero :
    Tendsto jacobiComodulus (𝓝[jacobiModulusDomain] 1) (𝓝[jacobiModulusDomain] 0) := by
  have h : Tendsto (fun k : ℂ => 1 - k ^ 2) (𝓝 (1 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℂ => 1 - k ^ 2) 1 := by fun_prop
    simpa using hc.tendsto
  have hcp : Tendsto (fun m : ℂ => m ^ (1 / 2 : ℂ)) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hc := continuousAt_cpow_zero_of_re_pos (z := (1 / 2 : ℂ)) (by norm_num)
    have hprod : ContinuousAt (fun m : ℂ => (m, (1 / 2 : ℂ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hcomp : ContinuousAt (fun m : ℂ => m ^ (1 / 2 : ℂ)) 0 :=
      hc.comp_of_eq hprod rfl
    simpa [zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)] using hcomp.tendsto
  have hq : Tendsto jacobiComodulus (𝓝[jacobiModulusDomain] 1) (𝓝 0) :=
    (hcp.comp h).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨hq, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact jacobiComodulus_mem_jacobiModulusDomain hk

/-- The squared complementary modulus tends to zero near modulus one. -/
private lemma tendsto_sq_comodulus_zero :
    Tendsto (fun k : ℂ => jacobiComodulus k ^ 2) (𝓝[jacobiModulusDomain] 1) (𝓝 0) :=
  tendsto_sq_modulus_zero.comp tendsto_comodulus_within_zero

/-- The lifted sine near modulus one, from the imaginary transformation. -/
private def snComodulusLift (z m : ℂ) : ℂ := I * (snLift (-I * z) m / cnLift (-I * z) m)

/-- The lifted cosine near modulus one, from the imaginary transformation. -/
private def cnComodulusLift (z m : ℂ) : ℂ := 1 / cnLift (-I * z) m

/-- The lifted delta amplitude near modulus one, from the imaginary transformation. -/
private def dnComodulusLift (z m : ℂ) : ℂ := dnLift (-I * z) m / cnLift (-I * z) m

/-- The sine factor in the imaginary transformation. -/
private lemma sin_neg_I_mul (z : ℂ) : sin (-I * z) = -I * sinh z := by
  rw [show -I * z = -(z * I) by ring, sin_neg, sin_mul_I]
  ring

/-- The cosine factor in the imaginary transformation. -/
private lemma cos_neg_I_mul (z : ℂ) : cos (-I * z) = cosh z := by
  rw [show -I * z = -(z * I) by ring, cos_neg, cos_mul_I]

/-- The lifted sine reduces to the hyperbolic tangent. -/
private lemma snComodulusLift_zero (z : ℂ) : snComodulusLift z 0 = tanh z := by
  rw [snComodulusLift, snLift_zero, cnLift_zero, sin_neg_I_mul, cos_neg_I_mul,
    tanh_eq_sinh_div_cosh]
  rw [mul_div_assoc, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- The lifted cosine reduces to the reciprocal hyperbolic cosine. -/
private lemma cnComodulusLift_zero (z : ℂ) : cnComodulusLift z 0 = 1 / cosh z := by
  rw [cnComodulusLift, cnLift_zero, cos_neg_I_mul]

/-- The lifted delta amplitude reduces to the reciprocal hyperbolic cosine. -/
private lemma dnComodulusLift_zero (z : ℂ) : dnComodulusLift z 0 = 1 / cosh z := by
  rw [dnComodulusLift, dnLift_zero, cnLift_zero, cos_neg_I_mul]

/-- The first complementary-modulus coefficients follow by differentiating the quotients. -/
private lemma jacobiComodulusLifts_first {z : ℂ} (hz : cosh z ≠ 0) :
    (AnalyticAt ℂ (snComodulusLift z) 0 ∧ HasDerivAt (snComodulusLift z)
      (-(z - sinh z * cosh z) / 4 / cosh z ^ 2) 0) ∧
    (AnalyticAt ℂ (cnComodulusLift z) 0 ∧ HasDerivAt (cnComodulusLift z)
      ((z - sinh z * cosh z) * tanh z / 4 / cosh z) 0) ∧
    (AnalyticAt ℂ (dnComodulusLift z) 0 ∧ HasDerivAt (dnComodulusLift z)
      ((z + sinh z * cosh z) * tanh z / 4 / cosh z) 0) := by
  obtain ⟨hs, hc, hd⟩ := jacobiLifts_first (-I * z)
  have hc0 : cnLift (-I * z) 0 ≠ 0 := by
    rw [cnLift_zero, cos_neg_I_mul]
    exact hz
  have hs' : HasDerivAt (snLift (-I * z)) (I * (z - sinh z * cosh z) * cosh z / 4) 0 := by
    apply hs.2.congr_deriv
    rw [sin_neg_I_mul, cos_neg_I_mul]
    ring
  have hc' : HasDerivAt (cnLift (-I * z)) (-(z - sinh z * cosh z) * sinh z / 4) 0 := by
    apply hc.2.congr_deriv
    rw [sin_neg_I_mul, cos_neg_I_mul]
    linear_combination ((z - sinh z * cosh z) * sinh z / 4) * I_sq
  have hd' : HasDerivAt (dnLift (-I * z)) (sinh z ^ 2 / 2) 0 := by
    apply hd.2.congr_deriv
    rw [sin_neg_I_mul]
    linear_combination -(sinh z ^ 2 / 2) * I_sq
  unfold snComodulusLift cnComodulusLift dnComodulusLift
  have hI : AnalyticAt ℂ (fun _ : ℂ => I) 0 := analyticAt_const
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0 := analyticAt_const
  refine ⟨⟨hI.mul (hs.1.div hc.1 hc0), ?_⟩,
    ⟨hone.div hc.1 hc0, ?_⟩, ⟨hd.1.div hc.1 hc0, ?_⟩⟩
  · have h := (hs'.div hc' hc0).const_mul I
    apply h.congr_deriv
    rw [snLift_zero, cnLift_zero, sin_neg_I_mul, cos_neg_I_mul]
    field_simp [hz]
    have hI : I * I = -1 := I_mul_I
    calc
      _ = I * I * (z - sinh z * cosh z) * (cosh z ^ 2 - sinh z ^ 2) := by ring
      _ = _ := by rw [hI, cosh_sq_sub_sinh_sq]; ring
  · have h := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div hc' hc0
    apply h.congr_deriv
    rw [cnLift_zero, cos_neg_I_mul, tanh_eq_sinh_div_cosh]
    field_simp [hz]
    ring
  · have h := hd'.div hc' hc0
    apply h.congr_deriv
    rw [dnLift_zero, cnLift_zero, cos_neg_I_mul, tanh_eq_sinh_div_cosh]
    field_simp [hz]
    ring

/-- Jacobi's imaginary transformation identifies the lifts near modulus one. -/
private lemma eventually_jacobi_eq_comodulusLifts (z : ℂ) :
    ∀ᶠ k in 𝓝[jacobiModulusDomain] 1,
      jacobiSn z k = snComodulusLift z (jacobiComodulus k ^ 2) ∧
      jacobiCn z k = cnComodulusLift z (jacobiComodulus k ^ 2) ∧
      jacobiDn z k = dnComodulusLift z (jacobiComodulus k ^ 2) := by
  have he := tendsto_comodulus_within_zero.eventually (eventually_jacobi_eq_lifts (-I * z))
  filter_upwards [he, self_mem_nhdsWithin] with k ⟨hs, hc, hd, hn⟩ hk
  have hi : I * (-I * z) = z := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h := jacobi_imaginary_transformation hk (-I * z)
  dsimp only at h
  rw [hi] at h
  obtain ⟨_, _, _, hsc, hdc, hnc, _⟩ := jacobiPQ_eq_div_of_regular_n hn
  exact ⟨by rw [h.1, hsc, hs, hc, snComodulusLift],
    by rw [h.2.1, hnc, hc, cnComodulusLift],
    by rw [h.2.2.1, hdc, hd, hc, dnComodulusLift]⟩



/-- DLMF 22.10.4: `sn(z,k) = sin z - k²(z - sin z cos z) cos z/4 + O(k⁴)` as `k → 0` in
`jacobiModulusDomain`, for fixed complex `z`. -/
@[dlmf 22.10.E4 "domain: k → 0 within jacobiModulusDomain, fixed z"]
theorem jacobiSn_isBigO_small_modulus (z : ℂ) :
    (fun k => jacobiSn z k - (sin z - k ^ 2 / 4 * (z - sin z * cos z) * cos z))
      =O[𝓝[jacobiModulusDomain] 0] fun k => k ^ 4 := by
  obtain ⟨hs, _, _⟩ := jacobiLifts_first z
  have h := (analyticAt_sub_affine_isBigO hs.1 hs.2 (snLift_zero z)).comp_tendsto
    tendsto_sq_modulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_lifts z] with k h
  simp only [Function.comp_apply, h.1]
  ring

/-- DLMF 22.10.5: `cn(z,k) = cos z + k²(z - sin z cos z) sin z/4 + O(k⁴)` as `k → 0`. -/
@[dlmf 22.10.E5 "domain: k → 0 within jacobiModulusDomain, fixed z"]
theorem jacobiCn_isBigO_small_modulus (z : ℂ) :
    (fun k => jacobiCn z k - (cos z + k ^ 2 / 4 * (z - sin z * cos z) * sin z))
      =O[𝓝[jacobiModulusDomain] 0] fun k => k ^ 4 := by
  obtain ⟨_, hc, _⟩ := jacobiLifts_first z
  have h := (analyticAt_sub_affine_isBigO hc.1 hc.2 (cnLift_zero z)).comp_tendsto
    tendsto_sq_modulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_lifts z] with k h
  simp only [Function.comp_apply, h.2.1]
  ring

/-- DLMF 22.10.6: `dn(z,k) = 1 - k² sin² z/2 + O(k⁴)` as `k → 0`. -/
@[dlmf 22.10.E6 "domain: k → 0 within jacobiModulusDomain, fixed z"]
theorem jacobiDn_isBigO_small_modulus (z : ℂ) :
    (fun k => jacobiDn z k - (1 - k ^ 2 / 2 * sin z ^ 2))
      =O[𝓝[jacobiModulusDomain] 0] fun k => k ^ 4 := by
  obtain ⟨_, _, hd⟩ := jacobiLifts_first z
  have h := (analyticAt_sub_affine_isBigO hd.1 hd.2 (dnLift_zero z)).comp_tendsto
    tendsto_sq_modulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_lifts z] with k h
  simp only [Function.comp_apply, h.2.2.1]
  ring

/-- DLMF 22.10.7: `sn(z,k) = tanh z - k'²(z - sinh z cosh z) sech² z/4 + O(k'⁴)` as `k → 1`
in `jacobiModulusDomain`, for fixed `z` with `cosh z ≠ 0`. -/
@[dlmf 22.10.E7 "domain: k → 1 within jacobiModulusDomain, fixed z with cosh z ≠ 0"]
theorem jacobiSn_isBigO_small_comodulus {z : ℂ} (hz : cosh z ≠ 0) :
    (fun k => jacobiSn z k - (tanh z - jacobiComodulus k ^ 2 / 4 * (z - sinh z * cosh z) /
      cosh z ^ 2)) =O[𝓝[jacobiModulusDomain] 1] fun k => jacobiComodulus k ^ 4 := by
  obtain ⟨hs, _, _⟩ := jacobiComodulusLifts_first hz
  have h := (analyticAt_sub_affine_isBigO hs.1 hs.2 (snComodulusLift_zero z)).comp_tendsto
    tendsto_sq_comodulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_comodulusLifts z] with k h
  simp only [Function.comp_apply, h.1]
  ring

/-- DLMF 22.10.8: `cn(z,k) = sech z + k'²(z - sinh z cosh z) tanh z sech z/4 + O(k'⁴)` as
`k → 1`, `cosh z ≠ 0`. -/
@[dlmf 22.10.E8 "domain: k → 1 within jacobiModulusDomain, fixed z with cosh z ≠ 0"]
theorem jacobiCn_isBigO_small_comodulus {z : ℂ} (hz : cosh z ≠ 0) :
    (fun k => jacobiCn z k - (1 / cosh z + jacobiComodulus k ^ 2 / 4 *
      (z - sinh z * cosh z) * tanh z / cosh z))
      =O[𝓝[jacobiModulusDomain] 1] fun k => jacobiComodulus k ^ 4 := by
  obtain ⟨_, hc, _⟩ := jacobiComodulusLifts_first hz
  have h := (analyticAt_sub_affine_isBigO hc.1 hc.2 (cnComodulusLift_zero z)).comp_tendsto
    tendsto_sq_comodulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_comodulusLifts z] with k h
  simp only [Function.comp_apply, h.2.1]
  ring

/-- DLMF 22.10.9: `dn(z,k) = sech z + k'²(z + sinh z cosh z) tanh z sech z/4 + O(k'⁴)` as
`k → 1`, `cosh z ≠ 0`. -/
@[dlmf 22.10.E9 "domain: k → 1 within jacobiModulusDomain, fixed z with cosh z ≠ 0"]
theorem jacobiDn_isBigO_small_comodulus {z : ℂ} (hz : cosh z ≠ 0) :
    (fun k => jacobiDn z k - (1 / cosh z + jacobiComodulus k ^ 2 / 4 *
      (z + sinh z * cosh z) * tanh z / cosh z))
      =O[𝓝[jacobiModulusDomain] 1] fun k => jacobiComodulus k ^ 4 := by
  obtain ⟨_, _, hd⟩ := jacobiComodulusLifts_first hz
  have h := (analyticAt_sub_affine_isBigO hd.1 hd.2 (dnComodulusLift_zero z)).comp_tendsto
    tendsto_sq_comodulus_zero
  refine h.congr' ?_ (.of_forall fun k => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_jacobi_eq_comodulusLifts z] with k h
  simp only [Function.comp_apply, h.2.2]
  ring

end DLMF.JacobiElliptic
