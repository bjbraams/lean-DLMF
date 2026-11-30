/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Core.Upstream
import DLMF.Hypergeometric.Clausen
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import DLMF.Zeta.IntegralReps.ExponentialKernels
import DLMF.Polylog.Basic.Dilog

/-!
# The Riemann zeta function at integer arguments: function values

Values of the Riemann zeta function at integers, and series and integrals for `ζ(2)`, `ζ(3)`,
`ζ(4)` and `ζ(2k+1)` (DLMF §25.6(i)).

## Main results

* `riemannZeta_six`: DLMF 25.6.1, `ζ(6) = π⁶/945`.
* `hasSum_multiple_sum_riemannZeta`: the multiple series DLMF 25.6.5.
* `riemannZeta_two_mul_add_one_eq_integral`: DLMF 25.6.6.
* `riemannZeta_two_eq_double_integral`: DLMF 25.6.7.
* `hasSum_riemannZeta_two_central_binom`, `hasSum_riemannZeta_three_central_binom`,
  `hasSum_riemannZeta_four_central_binom`: central binomial series DLMF 25.6.8–25.6.10.

## Implementation notes

Mathlib proves `ζ(0) = -1/2`, `ζ(2) = π²/6`, `ζ(4) = π⁴/90` (25.6.1), Euler's `ζ(2n)` formula
(25.6.2), `ζ(-n)` (25.6.3, for all `n ≥ 0`) and the trivial zeros (25.6.4); the pointers are in
`DLMF.Core.UpstreamElementary` and `DLMF.Zeta.MathlibCoverage`.
-/

public noncomputable section

open Complex Filter Topology MeasureTheory Set Finset
open scoped Real Nat

namespace DLMF.Zeta

/-! ### §25.6(i) Function values -/

-- DLMF 25.6.1 at 4 is Mathlib's `_root_.riemannZeta_four`.
dlmf_upstream 25.6.E1 _root_.riemannZeta_four "exact: ζ(4) = π⁴/90"

/-- DLMF 25.6.1: `ζ(6) = π⁶/945` (from Mathlib's `riemannZeta_two_mul_nat`). -/
@[dlmf 25.6.E1]
theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  norm_num [hb, Nat.factorial] at h
  rw [h]; ring

/-- The decreasing logarithmic involution that exchanges the two zeta integral kernels. -/
private def logInvolution (t : ℝ) : ℝ := -Real.log (1 - Real.exp (-t))

/-- Positivity, involutivity, and the Jacobian of the logarithmic involution. -/
private lemma logInvolution_pos_involutive_hasDerivAt {t : ℝ} (ht : 0 < t) :
    0 < logInvolution t ∧
      logInvolution (logInvolution t) = t ∧
      HasDerivAt logInvolution
        (-(Real.exp (logInvolution t) - 1)) t := by
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : 0 < 1 - Real.exp (-t) := by linarith
  have hφ : 0 < logInvolution t := by
    dsimp [logInvolution]
    exact neg_pos.mpr (Real.log_neg h1 (by linarith))
  have hinv : logInvolution (logInvolution t) = t := by
    dsimp [logInvolution]
    rw [neg_neg, Real.exp_log h1, sub_sub_cancel, Real.log_exp, neg_neg]
  refine ⟨hφ, hinv, ?_⟩
  have hd := (((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_id t).neg.exp)).log h1.ne').neg
  convert hd using 1
  · funext x; rfl
  · dsimp [logInvolution]
    rw [Real.exp_neg, Real.exp_log h1]
    field_simp
    ring

/-- Powers of the logarithmic involution integrate to the corresponding zeta value. -/
private lemma integral_logInvolution_pow {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ => logInvolution t ^ k) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (logInvolution t ^ k : ℂ)) =
        k ! * riemannZeta (k + 1) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ k / (cexp t - 1)
  have hφ : logInvolution '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (logInvolution_pos_involutive_hasDerivAt hu).1
    · intro ht
      exact ⟨logInvolution t, (logInvolution_pos_involutive_hasDerivAt ht).1,
        (logInvolution_pos_involutive_hasDerivAt ht).2.1⟩
  have hinj : InjOn logInvolution (Ioi 0) := by
    intro a ha b hb hab
    have h := congrArg logInvolution hab
    simpa [(logInvolution_pos_involutive_hasDerivAt ha).2.1,
      (logInvolution_pos_involutive_hasDerivAt hb).2.1] using h
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt logInvolution
      (-(Real.exp (logInvolution t) - 1)) (Ioi 0) t :=
    fun t ht => (logInvolution_pos_involutive_hasDerivAt ht).2.2.hasDerivWithinAt
  have hcomp : ∀ t ∈ Ioi (0 : ℝ),
      |-(Real.exp (logInvolution t) - 1)| • g (logInvolution t) =
        (logInvolution t ^ k : ℂ) := by
    intro t ht
    have hp : 0 < Real.exp (logInvolution t) - 1 := by
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (logInvolution_pos_involutive_hasDerivAt ht).1)
    rw [abs_neg, abs_of_pos hp]
    dsimp [g]
    rw [ofReal_sub, ofReal_exp, ofReal_one]
    exact mul_div_cancel₀ _ (by exact_mod_cast hp.ne')
  have hs : (1 : ℝ) < ((k : ℂ) + 1).re := by simp; exact_mod_cast hk
  have hker := riemannZeta_eq_integral_exp_sub_one hs
  have hgi : IntegrableOn g (Ioi 0) := by
    simpa only [g, add_sub_cancel_right, cpow_natCast] using hker.1
  have hval : ∫ t in Ioi (0 : ℝ), g t = k ! * riemannZeta (k + 1) := by
    have hγ : Gamma ((k : ℂ) + 1) = (k ! : ℂ) := Gamma_nat_eq_factorial k
    have h := hker.2
    change riemannZeta ((k : ℂ) + 1) = _ at h
    simp only [add_sub_cancel_right, cpow_natCast] at h
    rw [h, hγ]
    dsimp [g]
    field_simp [show (k ! : ℂ) ≠ 0 by exact_mod_cast k.factorial_ne_zero]
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hinj g).mp (by rwa [hφ])
  have hI' : IntegrableOn (fun t : ℝ => (logInvolution t ^ k : ℂ)) (Ioi 0) :=
    hI.congr (ae_restrict_of_forall_mem measurableSet_Ioi hcomp)
  refine ⟨?_, ?_⟩
  · convert hI'.re using 1
    funext t
    simp [← ofReal_pow]
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
    rw [hφ, hval, setIntegral_congr_fun measurableSet_Ioi hcomp] at h
    exact h.symm

/-- A finite power of a nonnegative convergent series is the sum over all finite tuples. -/
private lemma hasSum_prod_fin_pow {a : ℕ → ℝ} {s : ℝ} (ha : HasSum a s)
    (hpos : ∀ n, 0 ≤ a n) (k : ℕ) :
    HasSum (fun n : Fin k → ℕ => ∏ i, a (n i)) (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ha.mul ih (ha.summable.mul_of_nonneg ih.summable hpos
      (fun n => prod_nonneg fun i _ => hpos (n i)))
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).hasSum_iff]
    convert h using 1
    · funext n
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    · rw [pow_succ]; ring

/-- The product logarithmic series has an elementary exponential integral at each tuple. -/
private lemma integral_prod_exp_div {k : ℕ} (hk : 1 ≤ k) (n : Fin k → ℕ) :
    (∫ t in Ioi (0 : ℝ), ∏ i, Real.exp (-((n i : ℝ) + 1) * t) / ((n i : ℝ) + 1)) =
      1 / ((∏ i, ((n i : ℝ) + 1)) * ∑ i, ((n i : ℝ) + 1)) := by
  let p : ℝ := ∏ i, ((n i : ℝ) + 1)
  let s : ℝ := ∑ i, ((n i : ℝ) + 1)
  have hs : 0 < s := by
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    exact sum_pos (fun i _ => by positivity) univ_nonempty
  have hf : (fun t : ℝ => ∏ i, Real.exp (-((n i : ℝ) + 1) * t) / ((n i : ℝ) + 1)) =
      fun t => Real.exp (-s * t) / p := by
    funext t
    rw [prod_div_distrib, ← Real.exp_sum]
    congr 2
    simp only [s, sum_mul, sum_neg_distrib, neg_mul]
  rw [hf, integral_div, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  dsimp [p, s]
  ring

/-- DLMF 25.6.5: for `k ≥ 1`,
`ζ(k+1) = (1/k!) ∑_{n₁,…,n_k ≥ 1} 1/(n₁⋯n_k (n₁ + ⋯ + n_k))`, stated as the (absolutely
convergent) sum of the `k`-fold series being `k! ζ(k+1)`; the summation variables are
`nᵢ + 1`, `nᵢ : ℕ`. -/
@[dlmf 25.6.E5]
theorem hasSum_multiple_sum_riemannZeta {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : Fin k → ℕ =>
        (1 : ℂ) / ((∏ i, ((n i : ℂ) + 1)) * ∑ i, ((n i : ℂ) + 1)))
      (k ! * riemannZeta (k + 1)) := by
  let F : (Fin k → ℕ) → ℝ → ℝ := fun n t =>
    ∏ i, Real.exp (-((n i : ℝ) + 1) * t) / ((n i : ℝ) + 1)
  have hFpos : ∀ n t, 0 ≤ F n t := fun n t => prod_nonneg fun i _ => by positivity
  have hsum : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n => F n t) (logInvolution t ^ k) := by
    intro t ht
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one
      (x := Real.exp (-t)) (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_lt_one_iff.mpr (by linarith [show 0 < t from ht]))
    have hbase : HasSum (fun j : ℕ => Real.exp (-((j : ℝ) + 1) * t) / ((j : ℝ) + 1))
        (logInvolution t) := by
      convert hlog using 1
      funext j
      rw [show -((j : ℝ) + 1) * t = ((j + 1 : ℕ) : ℝ) * (-t) by push_cast; ring,
        Real.exp_nat_mul]
      rfl
    exact hasSum_prod_fin_pow hbase (fun j => by positivity) k
  have hI := integral_logInvolution_pow hk
  have hB : IntegrableOn (fun t : ℝ => ∑' n : Fin k → ℕ, F n t) (Ioi 0) := by
    refine hI.1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).tsum_eq.symm
  have hs := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0)) F
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hFpos n t)])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hsum t ht).summable)
    hB (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hsum t ht)
  have hsC := Complex.ofRealCLM.hasSum hs
  have hval : Complex.ofRealCLM (∫ t in Ioi (0 : ℝ), logInvolution t ^ k) =
      k ! * riemannZeta (k + 1) := by
    rw [Complex.ofRealCLM_apply, ← integral_complex_ofReal]
    simpa only [ofReal_pow] using hI.2
  rw [hval] at hsC
  refine hsC.congr_fun fun n => ?_
  rw [show (fun t => F n t) = fun t : ℝ =>
      ∏ i, Real.exp (-((n i : ℝ) + 1) * t) / ((n i : ℝ) + 1) from rfl,
    integral_prod_exp_div hk n]
  simp only [Complex.ofRealCLM_apply]
  push_cast
  rfl

/-- `sin(2πnt) cot(πt) = ∑_{j<n} (cos(2π(j+1)t) + cos(2πjt))` where `sin(πt) ≠ 0`. -/
private lemma sin_mul_cot_eq_sum_cos {t : ℝ} (ht : Real.sin (π * t) ≠ 0) (n : ℕ) :
    Real.sin (2 * π * n * t) * Real.cot (π * t) =
      ∑ j ∈ range n, (Real.cos (2 * π * (j + 1) * t) + Real.cos (2 * π * j * t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, Real.cot_eq_cos_div_sin]
    push_cast
    set A := 2 * π * n * t
    set B := π * t
    rw [show 2 * π * ((n : ℝ) + 1) * t = A + 2 * B by simp only [A, B]; ring]
    rw [Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    field_simp
    linear_combination (2 * Real.cos B * Real.sin A) * Real.sin_sq_add_cos_sq B

/-- `|sin(2πnt) cot(πt)| ≤ 2n`. -/
private lemma abs_sin_mul_cot_le (t : ℝ) (n : ℕ) :
    |Real.sin (2 * π * n * t) * Real.cot (π * t)| ≤ 2 * n := by
  by_cases ht : Real.sin (π * t) = 0
  · rw [Real.cot_eq_cos_div_sin, ht, div_zero, mul_zero, abs_zero]; positivity
  rw [sin_mul_cot_eq_sum_cos ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range n, |Real.cos (2 * π * (j + 1) * t) + Real.cos (2 * π * j * t)|
      ≤ ∑ _j ∈ range n, (2 : ℝ) := sum_le_sum fun j _ => (abs_add_le _ _).trans (by
        linarith [Real.abs_cos_le_one (2 * π * (j + 1) * t), Real.abs_cos_le_one (2 * π * j * t)])
    _ = 2 * n := by simp; ring

/-- `∫₀¹ cos(2πjt) dt = 0` for `j ≥ 1`. -/
private lemma integral_cos_two_pi_mul_natCast {j : ℕ} (hj : j ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * π * j * t) = 0 := by
  have hc : (2 * π * j : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.sin (2 * π * j * t) / (2 * π * j)) (fun t _ => ?_)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (2 * π * j * t)).intervalIntegrable 0 1)]
  · rw [mul_one, show 2 * π * (j : ℝ) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  · have := ((hasDerivAt_id t).const_mul (2 * π * j)).sin.div_const (2 * π * j)
    convert this using 1
    · rfl
    · rw [id_eq, mul_one, mul_div_assoc, div_self hc, mul_one]

open scoped Interval in
/-- `∫₀¹ sin(2πnt) cot(πt) dt = 1` for `n ≥ 1`. -/
private lemma integral_sin_mul_cot {n : ℕ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * π * n * t) * Real.cot (π * t) = 1 := by
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι (0 : ℝ) 1 →
      Real.sin (2 * π * n * t) * Real.cot (π * t) =
      ∑ j ∈ range n, (Real.cos (2 * π * (j + 1) * t) + Real.cos (2 * π * j * t)) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine sin_mul_cot_eq_sum_cos ?_ n
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [lt_of_le_of_ne ht.2 ht1, Real.pi_pos])).ne'
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum]
  · have : ∀ j ∈ range n, ∫ t in (0 : ℝ)..1,
        (Real.cos (2 * π * (j + 1) * t) + Real.cos (2 * π * j * t)) = if j = 0 then 1 else 0 := by
      intro j _
      rw [intervalIntegral.integral_add, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        integral_cos_two_pi_mul_natCast (by omega)]
      · split_ifs with h
        · subst h; simp
        · rw [integral_cos_two_pi_mul_natCast h]; simp
      all_goals exact (by fun_prop : Continuous fun t : ℝ => Real.cos _).intervalIntegrable 0 1
    rw [sum_congr rfl this, sum_ite_eq' (range n) 0]
    simp [Nat.pos_of_ne_zero hn]
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ =>
      Real.cos (2 * π * ((j : ℝ) + 1) * t) + Real.cos (2 * π * j * t)).intervalIntegrable 0 1

/-- DLMF 25.6.6: for `k ≥ 1`,
`ζ(2k+1) = ((-1)^{k+1} (2π)^{2k+1} / (2(2k+1)!)) ∫₀¹ B_{2k+1}(t) cot(πt) dt`; the integrand is
bounded (`B_{2k+1}` vanishes at `0` and `1`). -/
@[dlmf 25.6.E6]
theorem riemannZeta_two_mul_add_one_eq_integral {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun t : ℝ => bernoulliFun (2 * k + 1) t * Real.cot (π * t))
        volume 0 1 ∧
      riemannZeta (2 * k + 1) = (((-1) ^ (k + 1) * (2 * π) ^ (2 * k + 1) /
        (2 * (2 * k + 1)!) * ∫ t in (0 : ℝ)..1,
          bernoulliFun (2 * k + 1) t * Real.cot (π * t) : ℝ) : ℂ) := by
  set c : ℝ := (-1) ^ (k + 1) * (2 * π) ^ (2 * k + 1) / 2 / (2 * k + 1)! with hc
  have hc0 : c ≠ 0 := by
    simp only [hc]
    have : ((2 * k + 1)! : ℝ) ≠ 0 := by positivity
    have : (2 * π) ^ (2 * k + 1) ≠ 0 := by positivity
    simp_all
  set F : ℕ → ℝ → ℝ := fun n t =>
    1 / (n : ℝ) ^ (2 * k + 1) * Real.sin (2 * π * n * t) * Real.cot (π * t) with hF
  set bound : ℕ → ℝ → ℝ := fun n _ => 2 * (1 / (n : ℝ) ^ (2 * k)) with hbound
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun n => F n t)
      (c * (bernoulliFun (2 * k + 1) t * Real.cot (π * t))) := by
    intro t ht
    have := (hasSum_one_div_nat_pow_mul_sin (by omega : k ≠ 0) ht).mul_right (Real.cot (π * t))
    convert this using 1
    simp only [hc, bernoulliFun]; ring
  have hFb : ∀ n t, ‖F n t‖ ≤ bound n t := by
    intro n t
    simp only [hF, hbound, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [mul_assoc, abs_mul, abs_of_pos (by positivity)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc 1 / (n : ℝ) ^ (2 * k + 1) * |Real.sin (2 * π * n * t) * Real.cot (π * t)|
        ≤ 1 / (n : ℝ) ^ (2 * k + 1) * (2 * n) :=
          mul_le_mul_of_nonneg_left (abs_sin_mul_cot_le t n) (by positivity)
      _ = 2 * (1 / (n : ℝ) ^ (2 * k)) := by rw [pow_succ]; field_simp
  have hbs : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ (2 * k))) :=
    (Real.summable_one_div_nat_pow.mpr (by omega)).mul_left 2
  have hmeasF : ∀ n, Measurable (F n) := fun n => by
    simp only [hF, Real.cot_eq_cos_div_sin]; fun_prop
  have hmeasf : Measurable (fun t => bernoulliFun (2 * k + 1) t * Real.cot (π * t)) := by
    have : Continuous (bernoulliFun (2 * k + 1)) := by
      unfold bernoulliFun; exact Polynomial.continuous _
    simp only [Real.cot_eq_cos_div_sin]
    exact this.measurable.mul (by fun_prop)
  -- integrability: `|f| ≤ (∑ bound)/|c|` on `[0,1]`
  have hint : IntervalIntegrable (fun t : ℝ => bernoulliFun (2 * k + 1) t * Real.cot (π * t))
      volume 0 1 := by
    refine (intervalIntegrable_const (c := (∑' n : ℕ, 2 * (1 / (n : ℝ) ^ (2 * k))) / |c|)).mono_fun'
      hmeasf.aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h := hlim t ⟨ht.1.le, ht.2⟩
    have hle : ‖c * (bernoulliFun (2 * k + 1) t * Real.cot (π * t))‖ ≤
        ∑' n : ℕ, 2 * (1 / (n : ℝ) ^ (2 * k)) := by
      rw [← h.tsum_eq]
      have hs : Summable (fun n => ‖F n t‖) :=
        hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hFb n t)
      exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun n => hFb n t) hs hbs)
    rw [norm_mul, Real.norm_eq_abs] at hle
    rw [le_div_iff₀ (abs_pos.mpr hc0), mul_comm]
    exact hle
  refine ⟨hint, ?_⟩
  have hI := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) bound (fun n => (hmeasF n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => hFb n t) (ae_of_all _ fun _ _ => hbs)
    (by simp only [hbound]; exact intervalIntegrable_const)
    (ae_of_all _ fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact hlim t ⟨ht.1.le, ht.2⟩)
  have hint_n : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, F n t = 1 / (n : ℝ) ^ (2 * k + 1) := by
    intro n
    have e : (fun t => F n t) = fun t => 1 / (n : ℝ) ^ (2 * k + 1) *
        (Real.sin (2 * π * n * t) * Real.cot (π * t)) := by
      funext t; simp only [hF]; ring
    rw [e, intervalIntegral.integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [integral_sin_mul_cot hn.ne', mul_one]
  simp only [hint_n, intervalIntegral.integral_const_mul] at hI
  have hz := zeta_nat_eq_tsum_of_gt_one (k := 2 * k + 1) (by omega)
  push_cast at hz
  rw [hz]
  have hC := (Complex.ofRealCLM.hasSum hI)
  simp only [ofRealCLM_apply] at hC
  push_cast at hC
  rw [hC.tsum_eq]
  simp only [hc]
  push_cast
  ring

open DLMF.Polylog in
/-- The dilogarithm kernel `-ln(1-x)/x` is integrable on `[0, 1]`. -/
private lemma intervalIntegrable_dilogKernel_zero_one :
    IntervalIntegrable dilogKernel volume 0 1 := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun t : ℝ => (polylogSeries 2 t).re)
    (continuousOn_re_polylogSeries_two.mono (by
      rw [Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc (by norm_num) le_rfl)) ?_ ?_
  · intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    exact hasDerivAt_re_polylogSeries_two (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
  · intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    exact dilogKernel_nonneg (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)

open DLMF.Polylog in
/-- `∫₀¹ dy/(1 - xy) = -ln(1-x)/x` for `0 ≤ x < 1` (the kernel `dilogKernel`). -/
private lemma integral_one_div_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ y in (0 : ℝ)..1, 1 / (1 - x * y) = dilogKernel x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx
  · simp [dilogKernel_zero]
  rw [dilogKernel_of_ne hx.ne']
  have hpos : ∀ y ∈ uIcc (0 : ℝ) 1, 0 < 1 - x * y := fun y hy => by
    rw [Set.uIcc_of_le zero_le_one] at hy
    nlinarith [hy.1, hy.2]
  have hc : ContinuousOn (fun y : ℝ => 1 / (1 - x * y)) (uIcc 0 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun y hy => (hpos y hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => -Real.log (1 - x * y) / x) (fun y hy => ?_)
    (hc.intervalIntegrable)]
  · simp
  · have h := (((hasDerivAt_id y).const_mul x).const_sub 1).log (hpos y hy).ne'
    have h2 := h.neg.div_const x
    convert h2 using 1
    · funext y; simp [neg_div]
    · simp only [id]
      field_simp

open DLMF.Polylog in
/-- DLMF 25.6.7: `ζ(2) = ∫₀¹ ∫₀¹ dx dy/(1 - xy)`; the integrand is integrable on the unit
square (it is singular only at `(1, 1)`). -/
@[dlmf 25.6.E7]
theorem riemannZeta_two_eq_double_integral :
    IntegrableOn (fun p : ℝ × ℝ => 1 / (1 - p.1 * p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      riemannZeta 2 = ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y) : ℝ) : ℂ) := by
  have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]; simp
  have hout : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y) =
      ∫ x in (0 : ℝ)..1, dilogKernel x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne1] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    exact integral_one_div_one_sub_mul hmem.1.le (lt_of_le_of_ne hmem.2 hx)
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable (fun p : ℝ × ℝ => 1 / (1 - p.1 * p.2)) := by fun_prop
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne1] with x hx hmem
      have hx1 : x < 1 := lt_of_le_of_ne hmem.2 hx
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      exact continuousOn_const.div (continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id)) fun y hy => by nlinarith [hy.1, hy.2, hmem.1]
    · have hk := intervalIntegrable_dilogKernel_zero_one
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hk
      refine hk.congr_fun_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne1] with x hx hmem
      have hx1 : x < 1 := lt_of_le_of_ne hmem.2 hx
      rw [← integral_one_div_one_sub_mul hmem.1 hx1, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have : 0 < 1 - x * y := by nlinarith [hy.1, hy.2, hmem.1]
      simp [Real.norm_eq_abs, abs_of_pos this]
  · rw [hout, ← Real.dilog, Real.dilog_one, riemannZeta_two]
    push_cast; ring

/-- DLMF 25.6.8: `ζ(2) = 3 ∑_{k≥1} 1/(k² binom(2k, k))`. Proved from Euler's `arcsin²` series
at `x = 1/2` (`DLMF.Hypergeometric.hasSum_recip_sq_mul_centralBinom`). -/
@[dlmf 25.6.E8]
theorem hasSum_riemannZeta_two_central_binom :
    HasSum (fun k : ℕ => (3 : ℂ) / (((k : ℂ) + 1) ^ 2 * ((2 * k + 2).choose (k + 1) : ℂ)))
      (riemannZeta 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr DLMF.Hypergeometric.hasSum_recip_sq_mul_centralBinom
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_pow two_ne_zero, zero_mul,
    div_zero, sub_zero] at h
  have h3 := (Complex.ofRealCLM.hasSum h).mul_left 3
  rw [riemannZeta_two]
  convert h3 using 1
  · funext k
    simp only [ofRealCLM_apply]
    push_cast
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  · simp only [ofRealCLM_apply]; push_cast; ring

/-- The weight `m!² (n-m)!/(n+m)! = 1/(C(n,m) C(n+m,m))` of van der Poorten's proof of 25.6.9. -/
private def centralWeight (n m : ℕ) : ℝ := (m ! : ℝ) ^ 2 * (n - m)! / (n + m)!

/-- The row identity `1/(p+1)³ + ∑_{m<k} (-1)^m/(2(m+1)³) (w(p+1,m+1) - w(p,m+1)) =
(-1)^k k!² (p-k)!/((p+1)² (p+1+k)!)` for `k ≤ p`. -/
private lemma centralWeight_row (p : ℕ) : ∀ k, k ≤ p →
    1 / ((p : ℝ) + 1) ^ 3 + ∑ m ∈ range k, (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) *
      (centralWeight (p + 1) (m + 1) - centralWeight p (m + 1)) =
      (-1 : ℝ) ^ k * (k ! : ℝ) ^ 2 * (p - k)! / (((p : ℝ) + 1) ^ 2 * (p + 1 + k)!) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [range_zero, sum_empty, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_pow, mul_one, Nat.sub_zero, one_mul]
    rw [Nat.factorial_succ]
    push_cast
    have : (p ! : ℝ) ≠ 0 := by positivity
    field_simp
  | succ k ih =>
    intro hk
    rw [sum_range_succ, ← add_assoc, ih (by omega)]
    obtain ⟨q, rfl⟩ : ∃ q, p = k + 1 + q := ⟨p - (k + 1), by omega⟩
    simp only [centralWeight]
    rw [show k + 1 + q - k = q + 1 by omega, show k + 1 + q + 1 - (k + 1) = q + 1 by omega,
      show k + 1 + q - (k + 1) = q by omega, show k + 1 + q + 1 + (k + 1) = (2 * k + q + 2) + 1 by
        omega, show k + 1 + q + (k + 1) = 2 * k + q + 2 by omega,
      show k + 1 + q + 1 + k = 2 * k + q + 2 by omega]
    rw [Nat.factorial_succ (2 * k + q + 2), Nat.factorial_succ q, Nat.factorial_succ k]
    push_cast
    have h1 : (q ! : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * k + q + 2)! : ℝ) ≠ 0 := by positivity
    have h3 : (k ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The diagonal identity `∑_{n<N} 1/(n+1)³ + ∑_{m<N} (-1)^m w(N,m+1)/(2(m+1)³) =
(5/2) ∑_{n<N} (-1)^n/((n+1)³ C(2n+2,n+1))`. -/
private lemma centralWeight_diagonal (N : ℕ) :
    ∑ n ∈ range N, 1 / ((n : ℝ) + 1) ^ 3 + ∑ m ∈ range N, (-1 : ℝ) ^ m /
      (2 * ((m : ℝ) + 1) ^ 3) * centralWeight N (m + 1) =
      ∑ n ∈ range N, (5 / 2 : ℝ) * (-1) ^ n /
        (((n : ℝ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ m ∈ range N, (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) *
        centralWeight (N + 1) (m + 1) =
        ∑ m ∈ range N, (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) *
          (centralWeight (N + 1) (m + 1) - centralWeight N (m + 1)) +
        ∑ m ∈ range N, (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) * centralWeight N (m + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    have hrow := centralWeight_row N N le_rfl
    rw [sum_range_succ, sum_range_succ (fun m => (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) *
      centralWeight (N + 1) (m + 1)), hsplit, sum_range_succ, ← ih]
    have hC : ((2 * N + 2).choose (N + 1) : ℝ) * (N + 1)! * (N + 1)! = (2 * N + 2)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show N + 1 ≤ 2 * N + 2 by omega)
      rw [show 2 * N + 2 - (N + 1) = N + 1 by omega] at this
      exact_mod_cast this
    have hw : centralWeight (N + 1) (N + 1) = ((N + 1)! : ℝ) ^ 2 / (2 * N + 2)! := by
      simp only [centralWeight, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [show N + 1 + (N + 1) = 2 * N + 2 by omega]
    rw [hw]
    have hrow' : 1 / ((N : ℝ) + 1) ^ 3 + ∑ m ∈ range N, (-1 : ℝ) ^ m /
        (2 * ((m : ℝ) + 1) ^ 3) * (centralWeight (N + 1) (m + 1) - centralWeight N (m + 1)) =
        (-1 : ℝ) ^ N * (N ! : ℝ) ^ 2 / (((N : ℝ) + 1) ^ 2 * (2 * N + 1)!) := by
      rw [hrow, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
        show N + 1 + N = 2 * N + 1 by omega]
    have hfac1 : ((N + 1)! : ℝ) = (N + 1) * N ! := by push_cast [Nat.factorial_succ]; ring
    have hfac2 : ((2 * N + 2)! : ℝ) = (2 * N + 2) * (2 * N + 1)! := by
      rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < ((2 * N + 2).choose (N + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h3 : ((2 * N + 1)! : ℝ) ≠ 0 := by positivity
    have h4 : (N ! : ℝ) ≠ 0 := by positivity
    have hcho : ((2 * N + 2).choose (N + 1) : ℝ) =
        (2 * N + 2) * (2 * N + 1)! / ((N + 1) * N !) ^ 2 := by
      rw [← hfac1, ← hfac2, ← hC]; field_simp
    linear_combination (norm := skip) hrow'
    rw [hcho, hfac1, hfac2]
    field_simp
    ring

/-- `0 ≤ w(N, j) ≤ 1/(N+1)` for `1 ≤ j ≤ N`. -/
private lemma centralWeight_le {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    0 ≤ centralWeight N j ∧ centralWeight N j ≤ 1 / ((N : ℝ) + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hjN
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ N + j by omega)
  rw [Nat.add_sub_cancel] at h2
  have hc1 : 1 ≤ N.choose j := Nat.choose_pos hjN
  have hc2 : N + 1 ≤ (N + j).choose j := by
    rw [← Nat.choose_symm_add]
    calc N + 1 = (N + 1).choose N := by rw [Nat.choose_succ_self_right]
      _ ≤ (N + j).choose N := Nat.choose_le_choose N (by omega)
  have hle : j ! ^ 2 * (N - j)! * (N + 1) ≤ (N + j)! := by
    rw [← h2, ← h1]
    have := Nat.mul_le_mul hc1 hc2
    calc j ! ^ 2 * (N - j)! * (N + 1) = 1 * (N + 1) * (j ! * (N - j)! * j !) := by ring
      _ ≤ N.choose j * (N + j).choose j * (j ! * (N - j)! * j !) :=
          Nat.mul_le_mul_right _ this
      _ = (N + j).choose j * j ! * (N.choose j * j ! * (N - j)!) := by ring
  have hle' : ((j ! : ℝ) ^ 2 * (N - j)!) * ((N : ℝ) + 1) ≤ (N + j)! := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (N + j)! := by positivity
  refine ⟨by unfold centralWeight; positivity, ?_⟩
  unfold centralWeight
  rw [div_le_div_iff₀ hpos (by positivity)]
  linarith

/-- DLMF 25.6.9: `ζ(3) = (5/2) ∑_{k≥1} (-1)^{k-1}/(k³ binom(2k, k))`. -/
@[dlmf 25.6.E9]
theorem hasSum_riemannZeta_three_central_binom :
    HasSum (fun k : ℕ => (5 / 2 : ℂ) * (-1) ^ k /
        (((k : ℂ) + 1) ^ 3 * ((2 * k + 2).choose (k + 1) : ℂ))) (riemannZeta 3) := by
  set g : ℕ → ℝ := fun n => (5 / 2 : ℝ) * (-1) ^ n /
    (((n : ℝ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℝ))
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 3
  have ha : Summable a := by
    have := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by simp [a]
  have hg : Summable g := by
    refine Summable.of_norm_bounded (g := fun n => (5 / 2 : ℝ) * a n) (ha.mul_left _) ?_
    intro n
    have hc : (1 : ℝ) ≤ ((2 * n + 2).choose (n + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    have hn : ‖g n‖ = (5 / 2 : ℝ) / (((n : ℝ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℝ)) := by
      simp only [g, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : (0 : ℝ) < ((2 * n + 2).choose (n + 1) : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      norm_num
    rw [hn, div_le_iff₀ (by positivity)]
    simp only [a]
    field_simp
    nlinarith
  -- the remainder tends to zero
  set K : ℝ := ∑' m, a m
  have hR : Tendsto (fun N : ℕ => ∑ m ∈ range N, (-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) *
      centralWeight N (m + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => K / ((N : ℝ) + 1)) (fun N => ?_) ?_
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ range N, ‖(-1 : ℝ) ^ m / (2 * ((m : ℝ) + 1) ^ 3) * centralWeight N (m + 1)‖
          ≤ ∑ m ∈ range N, a m * (1 / ((N : ℝ) + 1)) := by
            refine sum_le_sum fun m hm => ?_
            have hm : m + 1 ≤ N := Finset.mem_range.mp hm
            obtain ⟨h0, h1⟩ := centralWeight_le (N := N) (j := m + 1) (by omega) hm
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_div,
              abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
            have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 := by positivity
            calc 1 / (2 * ((m : ℝ) + 1) ^ 3) * centralWeight N (m + 1)
                ≤ a m * centralWeight N (m + 1) := by
                  refine mul_le_mul_of_nonneg_right ?_ h0
                  simp only [a]
                  rw [div_le_div_iff₀ (by positivity) hpos]; linarith
              _ ≤ a m * (1 / ((N : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left h1 (by simp only [a]; positivity)
        _ = (∑ m ∈ range N, a m) * (1 / ((N : ℝ) + 1)) := by rw [sum_mul]
        _ ≤ K * (1 / ((N : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact ha.sum_le_tsum _ (fun m _ => by simp only [a]; positivity)
        _ = K / ((N : ℝ) + 1) := by ring
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul K
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      ring
  have hlim : Tendsto (fun N => ∑ n ∈ range N, g n) atTop (𝓝 K) := by
    have := ha.hasSum.tendsto_sum_nat.add hR
    rw [add_zero] at this
    exact this.congr fun N => centralWeight_diagonal N
  have hgK : HasSum g K := (hg.hasSum_iff_tendsto_nat).mpr hlim
  have hz : riemannZeta 3 = ((K : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp only [a]
    push_cast
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, cpow_natCast]
  rw [hz]
  convert (Complex.ofRealCLM.hasSum hgK) using 1
  · funext k
    simp only [g, ofRealCLM_apply]
    push_cast
    ring
  · simp

/-- DLMF 25.6.10: `ζ(4) = (36/17) ∑_{k≥1} 1/(k⁴ binom(2k, k))`. -/
@[dlmf 25.6.E10]
theorem hasSum_riemannZeta_four_central_binom :
    HasSum (fun k : ℕ => (36 / 17 : ℂ) /
        (((k : ℂ) + 1) ^ 4 * ((2 * k + 2).choose (k + 1) : ℂ))) (riemannZeta 4) := by
  sorry


end DLMF.Zeta
