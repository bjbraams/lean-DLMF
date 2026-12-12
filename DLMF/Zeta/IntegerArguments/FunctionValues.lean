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
import Mathlib.Analysis.PSeries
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

/-! ### The inverse central binomial series for ζ(4)

The two recurrence pairs are the coefficients of the squared parameter in the
Leshchiner and Bailey–Borwein–Bradley pairs. The finite rectangle identity removes
the interior terms. The difference of their initial columns cancels the harmonic
sums and the outer boundary terms tend to zero.
-/

section

open Nat
set_option maxHeartbeats 600000

/-- Partial sum of the reciprocal squares through n. -/
private def harmonicSquare (n : ℕ) : ℝ := ∑ m ∈ range n, 1 / ((m : ℝ) + 1)^2

/-- Increment of the partial sum of reciprocal squares. -/
private lemma harmonicSquare_succ (n : ℕ) :
    harmonicSquare (n+1) = harmonicSquare n + 1 / ((n : ℝ) + 1)^2 := by
  simp [harmonicSquare, sum_range_succ]

/-- Factorial weight in Leshchiner’s summation for the fourth zeta value. -/
private def leshchinerWeight (n k : ℕ) : ℝ :=
  (-1)^k * (k ! : ℝ) * (n ! : ℝ)^2 / ((2*n+k+1)! : ℝ)

/-- Factorial weight in the Bailey–Borwein–Bradley summation. -/
private def baileyBorweinBradleyWeight (n k : ℕ) : ℝ :=
  (n ! : ℝ)^4 * (k ! : ℝ)^2 / ((2*n)! * ((n+k+1)! : ℝ)^2)

/-- Shift the first index of the Leshchiner weight. -/
private lemma leshchinerWeight_succ_left (n k : ℕ) :
    leshchinerWeight (n+1) k = leshchinerWeight n k *
      (((n : ℝ)+1)^2 / ((2*n+k+2:ℝ)*(2*n+k+3))) := by
  unfold leshchinerWeight
  rw [show 2*(n+1)+k+1=(2*n+k+1)+1+1 by omega,
    Nat.factorial_succ (2*n+k+1+1), Nat.factorial_succ (2*n+k+1), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- Shift the second index of the Leshchiner weight. -/
private lemma leshchinerWeight_succ_right (n k : ℕ) :
    leshchinerWeight n (k+1) = leshchinerWeight n k * (-((k:ℝ)+1)/(2*n+k+2)) := by
  unfold leshchinerWeight
  rw [show 2*n+(k+1)+1=(2*n+k+1)+1 by omega,
    Nat.factorial_succ (2*n+k+1), Nat.factorial_succ k, pow_succ]
  push_cast
  field_simp
  ring

/-- Shift the first index of the Bailey–Borwein–Bradley weight. -/
private lemma baileyBorweinBradleyWeight_succ_left (n k : ℕ) :
    baileyBorweinBradleyWeight (n+1) k = baileyBorweinBradleyWeight n k *
      (((n:ℝ)+1)^4 / ((2*n+2:ℝ)*(2*n+1)*(n+k+2)^2)) := by
  unfold baileyBorweinBradleyWeight
  rw [show 2*(n+1)=2*n+1+1 by omega, show n+1+k+1=n+k+1+1 by omega,
    Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ (n+k+1),
    Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- Shift the second index of the Bailey–Borwein–Bradley weight. -/
private lemma baileyBorweinBradleyWeight_succ_right (n k : ℕ) :
    baileyBorweinBradleyWeight n (k+1) = baileyBorweinBradleyWeight n k *
      (((k:ℝ)+1)^2 / (n+k+2)^2) := by
  unfold baileyBorweinBradleyWeight
  rw [show n+(k+1)+1=n+k+1+1 by omega, Nat.factorial_succ (n+k+1), Nat.factorial_succ k]
  push_cast
  field_simp
  ring

/-- Row summand of the Leshchiner telescoping identity. -/
private def leshchinerF (n k : ℕ) : ℝ :=
  let s : ℝ := n+k+1
  leshchinerWeight n k * ((1/s^2 - harmonicSquare n) / s)

/-- Column summand of the Leshchiner telescoping identity. -/
private def leshchinerG (n k : ℕ) : ℝ :=
  let s : ℝ := n+k+1
  let b : ℝ := 3*((n:ℝ)+1)^2 + (k:ℝ)^2 + 4*(k:ℝ)*((n:ℝ)+1)
  leshchinerWeight n k * ((1 + b * (1/s^2 - harmonicSquare n)) / (2*(2*n+k+2)*s^2))

/-- Row summand of the Bailey–Borwein–Bradley telescoping identity. -/
private def baileyBorweinBradleyF (n k : ℕ) : ℝ :=
  baileyBorweinBradleyWeight n k *
    (harmonicSquare (n+k+1) - 4*harmonicSquare n - harmonicSquare k)

/-- Column summand of the Bailey–Borwein–Bradley telescoping identity. -/
private def baileyBorweinBradleyG (n k : ℕ) : ℝ :=
  baileyBorweinBradleyF n k * ((3*((n:ℝ)+1)+2*k) / (2*(2*n+1)))

/-- Leshchiner’s identity equating consecutive differences in the two indices. -/
private lemma leshchiner_recurrence (n k : ℕ) :
    leshchinerF (n+1) k - leshchinerF n k = leshchinerG n (k+1) - leshchinerG n k := by
  simp only [leshchinerF, leshchinerG, leshchinerWeight_succ_left, leshchinerWeight_succ_right,
    harmonicSquare_succ n, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Bailey–Borwein–Bradley identity equating consecutive differences in the two indices. -/
private lemma baileyBorweinBradley_recurrence (n k : ℕ) :
    baileyBorweinBradleyF (n+1) k - baileyBorweinBradleyF n k =
      baileyBorweinBradleyG n (k+1) - baileyBorweinBradleyG n k := by
  unfold baileyBorweinBradleyG baileyBorweinBradleyF
  rw [baileyBorweinBradleyWeight_succ_left, baileyBorweinBradleyWeight_succ_right,
    show n+1+k+1=n+k+1+1 by omega, show n+(k+1)+1=n+k+1+1 by omega,
    harmonicSquare_succ (n+k+1), harmonicSquare_succ n, harmonicSquare_succ k]
  push_cast
  field_simp
  ring

/-- Six times the Leshchiner row term minus the Bailey–Borwein–Bradley row term. -/
private def zetaFourF (n k : ℕ) : ℝ := 6*leshchinerF n k - baileyBorweinBradleyF n k
/-- Six times the Leshchiner column term minus the Bailey–Borwein–Bradley column term. -/
private def zetaFourG (n k : ℕ) : ℝ := 6*leshchinerG n k - baileyBorweinBradleyG n k

/-- Telescoping relation for the combined fourth zeta summands. -/
private lemma zetaFour_recurrence (n k : ℕ) :
    zetaFourF (n+1) k - zetaFourF n k = zetaFourG n (k+1) - zetaFourG n k := by
  unfold zetaFourF zetaFourG
  linear_combination 6 * leshchiner_recurrence n k - baileyBorweinBradley_recurrence n k

/-- A finite sum of consecutive differences reduces to the endpoint difference. -/
private lemma range_sum_consecutive_difference (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, (f (k+1) - f k)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N hN => rw [sum_range_succ, hN]; ring

/-- Sum the fourth zeta recurrence over a finite rectangle. -/
private lemma zetaFour_rectangle (N : ℕ) :
    (∑ k ∈ range N, zetaFourF 0 k) =
      (∑ n ∈ range N, zetaFourG n 0) +
      (∑ k ∈ range N, zetaFourF N k) - (∑ n ∈ range N, zetaFourG n N) := by
  have H :
      (∑ n ∈ range N, ∑ k ∈ range N, (zetaFourF (n+1) k - zetaFourF n k)) =
        ∑ n ∈ range N, ∑ k ∈ range N, (zetaFourG n (k+1) - zetaFourG n k) :=
    sum_congr rfl fun n _ => sum_congr rfl fun k _ => zetaFour_recurrence n k
  rw [sum_comm] at H
  have hl :
      (∑ k ∈ range N, ∑ n ∈ range N, (zetaFourF (n+1) k - zetaFourF n k)) =
        ∑ k ∈ range N, (zetaFourF N k - zetaFourF 0 k) :=
    sum_congr rfl fun k _ => range_sum_consecutive_difference (fun n => zetaFourF n k) N
  have hr :
      (∑ n ∈ range N, ∑ k ∈ range N, (zetaFourG n (k+1) - zetaFourG n k)) =
        ∑ n ∈ range N, (zetaFourG n N - zetaFourG n 0) :=
    sum_congr rfl fun n _ => range_sum_consecutive_difference (zetaFourG n) N
  rw [hl, hr, sum_sub_distrib, sum_sub_distrib] at H
  linarith

/-- The product of two factorials is bounded by the factorial of the sum. -/
private lemma factorial_mul_le_factorial_add (n k : ℕ) :
    (n ! : ℝ) * (k ! : ℝ) ≤ ((n+k)! : ℝ) := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := n+k) (k := n) (by omega)
  rw [Nat.add_sub_cancel_left] at he
  have hc : 1 ≤ (n+k).choose n := Nat.choose_pos (by omega)
  exact_mod_cast (show n ! * k ! ≤ (n+k)! by
    calc n ! * k ! = 1 * n ! * k ! := by simp
      _ ≤ (n+k).choose n * n ! * k ! :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = (n+k)! := he)

/-- The square of n factorial is bounded by the factorial of 2n. -/
private lemma factorial_sq_le_factorial_two_mul (n : ℕ) :
    (n ! : ℝ)^2 ≤ ((2*n)! : ℝ) := by
  simpa only [two_mul, pow_two] using factorial_mul_le_factorial_add n n

/-- The central binomial coefficient of order n is at least n + 1. -/
private lemma centralBinomial_ge_succ (n : ℕ) : (n : ℝ)+1 ≤ ((2*n).choose n : ℝ) := by
  by_cases hn : n=0
  · subst n
    norm_num
  have H := Nat.choose_le_choose n (show n+1 ≤ 2*n by omega)
  rw [Nat.choose_succ_self_right] at H
  exact_mod_cast H

/-- Absolute bound on the Leshchiner factorial weight. -/
private lemma abs_leshchinerWeight_le (n k : ℕ) :
    |leshchinerWeight n k| ≤ 1 / (2*(n:ℝ)+k+1) := by
  unfold leshchinerWeight
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (((2*n+k+1)! : ℕ) : ℝ)), abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (n ! : ℝ)^2), one_mul]
  have h : (k ! : ℝ) * (n ! : ℝ)^2 ≤ ((2*n+k)! : ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (factorial_sq_le_factorial_two_mul n) (by positivity)).trans
      (factorial_mul_le_factorial_add (2*n) k)
  rw [Nat.factorial_succ (2*n+k)]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa only [mul_comm (2*(n:ℝ)+k+1)] using
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*(n:ℝ)+k+1)

/-- Factorial expression for the Bailey–Borwein–Bradley weight. -/
private lemma baileyBorweinBradleyWeight_eq (n k : ℕ) :
    baileyBorweinBradleyWeight n k =
      1 / ((2*n).choose n : ℝ) * ((n ! : ℝ) * (k ! : ℝ) / ((n+k+1)! : ℝ))^2 := by
  have hc : (0 : ℝ) < ((2*n).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
  rw [show 2*n-n=n by omega] at he
  have h : ((2*n).choose n : ℝ) * (n ! : ℝ)^2 = ((2*n)! : ℝ) := by
    exact_mod_cast (show (2*n).choose n * n ! ^ 2 = (2*n)! by simpa [pow_two, mul_assoc] using he)
  unfold baileyBorweinBradleyWeight
  rw [← h]
  field_simp

/-- Upper bound on the Bailey–Borwein–Bradley weight. -/
private lemma baileyBorweinBradleyWeight_le (n k : ℕ) :
    baileyBorweinBradleyWeight n k ≤ 1 / (((n:ℝ)+1)*(n+k+1)^2) := by
  rw [baileyBorweinBradleyWeight_eq]
  have hf :
      (n ! : ℝ) * (k ! : ℝ) / ((n+k+1)! : ℝ) ≤ 1 / ((n:ℝ)+k+1) := by
    rw [Nat.factorial_succ (n+k)]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [mul_comm ((n:ℝ)+k+1)] using
      mul_le_mul_of_nonneg_right (factorial_mul_le_factorial_add n k)
        (by positivity : 0 ≤ (n:ℝ)+k+1)
  have h1 := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) (centralBinomial_ge_succ n)
  have h2 := pow_le_pow_left₀ (by positivity) hf 2
  calc 1 / ((2*n).choose n : ℝ) * ((n ! : ℝ) * (k ! : ℝ) / ((n+k+1)! : ℝ))^2 ≤
        (1 / ((n:ℝ)+1)) * (1 / ((n:ℝ)+k+1))^2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [one_div, one_div, one_div, mul_inv_rev, inv_pow, mul_comm]

/-- Nonnegativity of the reciprocal square partial sums. -/
private lemma harmonicSquare_nonneg (n : ℕ) : 0 ≤ harmonicSquare n := by
  unfold harmonicSquare
  positivity

/-- The partial sums of reciprocal squares have a common bound at least one. -/
private lemma exists_harmonicSquare_bound : ∃ C ≥ (1:ℝ), ∀ n, harmonicSquare n ≤ C := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hs : Summable (fun m : ℕ => 1 / ((m : ℝ)+1)^2) :=
    (summable_nat_add_iff 1).mpr h |>.congr fun n => by simp
  refine ⟨max 1 (∑' m : ℕ, 1 / ((m:ℝ)+1)^2), le_max_left _ _, fun n => ?_⟩
  exact (hs.sum_le_tsum (range n) (fun _ _ => by positivity)).trans (le_max_right _ _)

/-- The absolute difference is at most the sum of absolute values. -/
private lemma abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Control the harmonic factor of the Leshchiner summand. -/
private lemma abs_leshchiner_factor_le {C : ℝ} (hH : ∀ n, harmonicSquare n ≤ C)
    (n k : ℕ) : |1 / ((n:ℝ)+k+1)^2 - harmonicSquare n| ≤ 1+C := by
  calc |1 / ((n:ℝ)+k+1)^2 - harmonicSquare n| ≤
      |1 / ((n:ℝ)+k+1)^2| + |harmonicSquare n| := abs_sub_le_abs_add _ _
    _ ≤ 1+C := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / ((n:ℝ)+k+1)^2),
        abs_of_nonneg (harmonicSquare_nonneg n)]
      refine add_le_add ?_ (hH n)
      rw [div_le_iff₀ (by positivity), one_mul]
      nlinarith [show 0 ≤ (n:ℝ)+(k:ℝ) by positivity]

/-- Control the harmonic factor of the Bailey–Borwein–Bradley summand. -/
private lemma abs_baileyBorweinBradley_factor_le {C : ℝ}
    (hH : ∀ n, harmonicSquare n ≤ C) (n k : ℕ) :
    |harmonicSquare (n+k+1) - 4*harmonicSquare n - harmonicSquare k| ≤ 6*C := by
  have h := abs_sub_le_abs_add (harmonicSquare (n+k+1) - 4*harmonicSquare n)
    (harmonicSquare k)
  have h' := abs_sub_le_abs_add (harmonicSquare (n+k+1)) (4*harmonicSquare n)
  refine h.trans ((add_le_add h' (le_refl |harmonicSquare k|)).trans ?_)
  rw [abs_of_nonneg (harmonicSquare_nonneg (n+k+1)), abs_of_nonneg (harmonicSquare_nonneg k),
    abs_of_nonneg (mul_nonneg (by norm_num) (harmonicSquare_nonneg n))]
  linarith [hH (n+k+1), hH n, hH k]

/-- Absolute bound on the Leshchiner row term. -/
private lemma abs_leshchinerF_le {C : ℝ} (hC : 1 ≤ C) (hH : ∀ n, harmonicSquare n ≤ C)
    (n k : ℕ) : |leshchinerF n k| ≤ (1+C) / ((n:ℝ)+k+1)^2 := by
  let s : ℝ := n+k+1
  have hs : 0 < s := by dsimp [s]; positivity
  have hw : |leshchinerWeight n k| ≤ 1 / s :=
    (abs_leshchinerWeight_le n k).trans (one_div_le_one_div_of_le hs
      (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  change |leshchinerWeight n k * ((1/s^2-harmonicSquare n)/s)| ≤ (1+C)/s^2
  rw [abs_mul, abs_div, abs_of_pos hs]
  calc
    _ ≤ (1/s)*((1+C)/s) := mul_le_mul hw
      (div_le_div_of_nonneg_right (abs_leshchiner_factor_le hH n k) hs.le)
      (by positivity) (by positivity)
    _ = _ := by field_simp [hs.ne']

/-- Absolute bound on the Leshchiner column term. -/
private lemma abs_leshchinerG_le {C : ℝ} (hC : 1 ≤ C) (hH : ∀ n, harmonicSquare n ≤ C)
    (n k : ℕ) : |leshchinerG n k| ≤ (1+3*(1+C)) / ((n:ℝ)+k+1)^2 := by
  let s : ℝ := n+k+1
  let t : ℝ := 2*n+k+2
  let b : ℝ := 3*((n:ℝ)+1)^2 + (k:ℝ)^2 + 4*(k:ℝ)*((n:ℝ)+1)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hsc : 1 ≤ s := by
    dsimp [s]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hs2 : 1 ≤ s^2 := by nlinarith
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb : b ≤ 3*s^2 := by
    dsimp [b,s]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) k)]
  have hw : |leshchinerWeight n k| ≤ 1 / s :=
    (abs_leshchinerWeight_le n k).trans (one_div_le_one_div_of_le hs
      (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hst : s ≤ t := by dsimp [s,t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCC : 0 ≤ 1+C := by linarith
  have ha :
      |1+b*(1/s^2 - harmonicSquare n)| ≤ (1+3*(1+C))*s^2 := by
    calc
      _ ≤ 1+b*|1/s^2-harmonicSquare n| := by
        have hh := abs_add_le (1:ℝ) (b*(1/s^2-harmonicSquare n))
        rwa [abs_one, abs_mul, abs_of_nonneg hb₀] at hh
      _ ≤ 1+3*s^2*(1+C) := by
        have hd : |1/s^2-harmonicSquare n| ≤ 1+C := abs_leshchiner_factor_le hH n k
        gcongr
      _ ≤ _ := by linarith
  change |leshchinerWeight n k * ((1+b*(1/s^2-harmonicSquare n))/(2*t*s^2))| ≤
    (1+3*(1+C))/s^2
  rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*t*s^2)]
  have hden : 0 < 2*t*s^2 := by positivity
  have hbound :
      |1+b*(1/s^2-harmonicSquare n)| / (2*t*s^2) ≤ (1+3*(1+C))/s := by
    exact (div_le_div_of_nonneg_right ha hden.le).trans (by
      rw [div_le_div_iff₀ hden hs]
      have h : s ≤ 2*t := by linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1+3*(1+C)) (sq_nonneg s),
        mul_le_mul_of_nonneg_left h (show 0 ≤ (1+3*(1+C))*s^2 by positivity)])
  calc
    _ ≤ (1/s)*((1+3*(1+C))/s) := mul_le_mul hw hbound (by positivity) (by positivity)
    _ = _ := by field_simp [hs.ne']

/-- Absolute bound on the Bailey–Borwein–Bradley row term. -/
private lemma abs_baileyBorweinBradleyF_le {C : ℝ}
    (hH : ∀ n, harmonicSquare n ≤ C) (n k : ℕ) :
    |baileyBorweinBradleyF n k| ≤ (6*C) / (((n:ℝ)+1)*(n+k+1)^2) := by
  unfold baileyBorweinBradleyF
  rw [abs_mul, abs_of_nonneg (by unfold baileyBorweinBradleyWeight; positivity)]
  calc
    _ ≤ (1 / (((n:ℝ)+1)*(n+k+1)^2))*(6*C) :=
      mul_le_mul (baileyBorweinBradleyWeight_le n k)
        (abs_baileyBorweinBradley_factor_le hH n k) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Absolute bound on the Bailey–Borwein–Bradley column term. -/
private lemma abs_baileyBorweinBradleyG_le {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ n, harmonicSquare n ≤ C) (n k : ℕ) :
    |baileyBorweinBradleyG n k| ≤ (18*C) / (((n:ℝ)+1)^2*(n+k+1)) := by
  let a : ℝ := n+1
  let s : ℝ := n+k+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : (3*a+2*k) / (2*(2*n+1)) ≤ 3*s/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    dsimp [a,s]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) k)]
  change |baileyBorweinBradleyF n k * ((3*a+2*k)/(2*(2*n+1)))| ≤ 18*C/(a^2*s)
  have hcoef : 0 ≤ (3*a+2*k) / (2*(2*n+1)) := by positivity
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ (6*C)/(a*s^2) * (3*s/a) :=
      mul_le_mul (abs_baileyBorweinBradleyF_le hH n k) hb hcoef (by positivity)
    _ = _ := by
      field_simp [ha.ne', hs.ne']
      ring

/-- Summability of the shifted real p-series for p greater than one. -/
private lemma summable_real_pSeries_succ {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ => 1/((n:ℝ)+1)^p) := by
  have h := (Real.summable_one_div_nat_pow (p := p)).mpr hp
  exact (summable_nat_add_iff 1).mpr h |>.congr fun n => by simp

/-- A reciprocal square bound forces the boundary sum to vanish in the limit. -/
private lemma tendsto_zero_boundary_of_square_bound {f : ℕ → ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ N k, |f N k| ≤ M / ((N:ℝ)+1)^2) :
    Tendsto (fun N => ∑ k ∈ range N, f N k) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
  rw [mul_zero] at ht
  refine squeeze_zero_norm (a := fun N : ℕ => M / ((N:ℝ)+1)) (fun N => ?_)
    (ht.congr fun N => by ring)
  refine (norm_sum_le _ _).trans ?_
  simp only [Real.norm_eq_abs]
  calc
    (∑ k ∈ range N, |f N k|) ≤ ∑ _ ∈ range N, M / ((N:ℝ)+1)^2 :=
      sum_le_sum fun k _ => h N k
    _ = (N:ℝ) * (M / ((N:ℝ)+1)^2) := by simp
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hM (Nat.cast_nonneg (α := ℝ) N)]

/-- The final row of the fourth zeta rectangle tends to zero. -/
private lemma tendsto_zero_zetaFour_row :
    Tendsto (fun N => ∑ k ∈ range N, zetaFourF N k) atTop (𝓝 0) := by
  obtain ⟨C, hC, hH⟩ := exists_harmonicSquare_bound
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine tendsto_zero_boundary_of_square_bound (M := 6*(1+C)+6*C) (by positivity) fun N k => ?_
  let a : ℝ := N+1
  let s : ℝ := N+k+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hS : a ≤ s := by dsimp [a,s]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha₁ : 1 ≤ a := by simp [a, Nat.cast_nonneg]
  have hs2 := pow_le_pow_left₀ ha.le hS 2
  have hs2' : a^2 ≤ a*s^2 := hs2.trans (le_mul_of_one_le_left (by positivity) ha₁)
  unfold zetaFourF
  calc
    |6*leshchinerF N k - baileyBorweinBradleyF N k| ≤
        6*|leshchinerF N k| + |baileyBorweinBradleyF N k| := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ))] using
        abs_sub_le_abs_add (6*leshchinerF N k) (baileyBorweinBradleyF N k)
    _ ≤ 6*((1+C)/a^2)+(6*C)/a^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left ((abs_leshchinerF_le hC hH N k).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hs2)) (by norm_num))
        ((abs_baileyBorweinBradleyF_le hH N k).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hs2'))
    _ = _ := by change _ = _ / a^2; ring

/-- The final Leshchiner column tends to zero. -/
private lemma tendsto_zero_leshchiner_column {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ n, harmonicSquare n ≤ C) :
    Tendsto (fun N => ∑ n ∈ range N, leshchinerG n N) atTop (𝓝 0) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine tendsto_zero_boundary_of_square_bound (M := 1+3*(1+C)) (by positivity) fun N k => ?_
  refine (abs_leshchinerG_le hC hH k N).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (N:ℝ)+1 ≤ (k:ℝ)+N+1) 2

/-- The final Bailey–Borwein–Bradley column tends to zero. -/
private lemma tendsto_zero_baileyBorweinBradley_column {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ n, harmonicSquare n ≤ C) :
    Tendsto (fun N => ∑ n ∈ range N, baileyBorweinBradleyG n N) atTop (𝓝 0) := by
  let h (n : ℕ) := 1/((n:ℝ)+1)^2
  have hh : Summable h := summable_real_pSeries_succ (p := 2) (by norm_num)
  let M := (18*C)*(∑' n, h n)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
  rw [mul_zero] at ht
  refine squeeze_zero_norm (a := fun N : ℕ => M/((N:ℝ)+1)) (fun N => ?_)
    (ht.congr fun N => by ring)
  refine (norm_sum_le _ _).trans ?_
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ ∑ n ∈ range N, ((18*C)/((N:ℝ)+1))*h n := by
      apply sum_le_sum
      intro n hn
      refine (abs_baileyBorweinBradleyG_le hC hH n N).trans ?_
      calc
        (18*C) / (((n:ℝ)+1)^2*(n+N+1)) ≤
            (18*C) / (((n:ℝ)+1)^2*((N:ℝ)+1)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        _ = _ := by
          dsimp only [h]
          field_simp
    _ = ((18*C)/((N:ℝ)+1)) * (∑ n ∈ range N, h n) := by rw [mul_sum]
    _ ≤ ((18*C)/((N:ℝ)+1)) * (∑' n, h n) :=
      mul_le_mul_of_nonneg_left (hh.sum_le_tsum (range N) fun _ _ => by unfold h; positivity)
        (by positivity)
    _ = _ := by dsimp only [M]; ring

/-- The final column of the fourth zeta rectangle tends to zero. -/
private lemma tendsto_zero_zetaFour_column :
    Tendsto (fun N => ∑ n ∈ range N, zetaFourG n N) atTop (𝓝 0) := by
  obtain ⟨C, hC, hH⟩ := exists_harmonicSquare_bound
  have h := ((tendsto_zero_leshchiner_column hC hH).const_mul 6).sub
    (tendsto_zero_baileyBorweinBradley_column (zero_le_one.trans hC) hH)
  simpa only [mul_zero, sub_zero, zetaFourG, sum_sub_distrib, ← mul_sum] using h

/-- Reciprocal fourth power divided by the corresponding central binomial coefficient. -/
private def binomialFourthTerm (n : ℕ) : ℝ :=
  1/((((n:ℝ)+1)^4) * ((2*n+2).choose (n+1) : ℝ))

/-- Positivity of the central binomial coefficient at a successor. -/
private lemma centralBinomial_succ_pos (n : ℕ) : (0 : ℝ) < ((2*n+2).choose (n+1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- Express the factorial at twice a successor using the central binomial coefficient. -/
private lemma factorial_two_succ_eq (n : ℕ) :
    (((2*n+2)! : ℕ) : ℝ) = ((2*n+2).choose (n+1) : ℝ)*((n:ℝ)+1)^2*(n ! : ℝ)^2 := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*n+2) (k := n+1) (by omega)
  rw [show 2*n+2-(n+1)=n+1 by omega, Nat.factorial_succ n] at he
  have he' : ((2*n+2).choose (n+1) : ℝ) * (((n:ℝ)+1)*(n ! : ℝ)) *
      (((n:ℝ)+1)*(n ! : ℝ)) = (((2*n+2)! : ℕ) : ℝ) := by exact_mod_cast he
  rw [← he']
  ring

/-- Evaluate the Leshchiner weight in column zero. -/
private lemma leshchinerWeight_zero_right (n : ℕ) :
    leshchinerWeight n 0 = 2/(((n:ℝ)+1)*((2*n+2).choose (n+1) : ℝ)) := by
  unfold leshchinerWeight
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, add_zero]
  have h := factorial_two_succ_eq n
  calc
    (n ! : ℝ)^2 / ((2*n+1)! : ℝ) =
        (2*(n:ℝ)+2)*(n ! : ℝ)^2 / (((2*n+2)! : ℕ) : ℝ) := by
      rw [show 2*n+2=2*n+1+1 by omega, Nat.factorial_succ (2*n+1)]
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [h]
      have hc := centralBinomial_succ_pos n
      field_simp

/-- Evaluate the Bailey–Borwein–Bradley weight in column zero. -/
private lemma baileyBorweinBradleyWeight_zero_right (n : ℕ) :
    baileyBorweinBradleyWeight n 0 =
      2*(2*(n:ℝ)+1)/(((n:ℝ)+1)^3*((2*n+2).choose (n+1) : ℝ)) := by
  unfold baileyBorweinBradleyWeight
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, add_zero]
  rw [Nat.factorial_succ n]
  push_cast
  calc
    _ = ((2*(n:ℝ)+2)*(2*n+1))*(n ! : ℝ)^2 /
        (((n:ℝ)+1)^2 * ((2*n+2)! : ℝ)) := by
      rw [show 2*n+2=2*n+1+1 by omega, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n)]
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [factorial_two_succ_eq]
      have hc := centralBinomial_succ_pos n
      field_simp

/-- The initial column is nine times the reciprocal binomial term. -/
private lemma zetaFourG_zero_right (n : ℕ) : zetaFourG n 0 = 9*binomialFourthTerm n := by
  unfold zetaFourG leshchinerG baileyBorweinBradleyG baileyBorweinBradleyF binomialFourthTerm
  rw [leshchinerWeight_zero_right, baileyBorweinBradleyWeight_zero_right]
  simp only [Nat.cast_zero, add_zero, zero_pow (show (2:ℕ) ≠ 0 by decide), mul_zero]
  rw [show harmonicSquare 0 = 0 by simp [harmonicSquare], sub_zero, harmonicSquare_succ n]
  have hc := centralBinomial_succ_pos n
  field_simp
  ring

/-- The initial Leshchiner row gives the alternating reciprocal fourth powers. -/
private lemma leshchinerF_zero_left (k : ℕ) :
    leshchinerF 0 k = (-1)^k/((k:ℝ)+1)^4 := by
  unfold leshchinerF leshchinerWeight
  simp only [harmonicSquare, range_zero, sum_empty, Nat.cast_zero, zero_add, sub_zero,
    Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, Nat.mul_zero]
  rw [Nat.factorial_succ k]
  push_cast
  field_simp

/-- Evaluate the initial Bailey–Borwein–Bradley row. -/
private lemma baileyBorweinBradleyF_zero_left (k : ℕ) :
    baileyBorweinBradleyF 0 k = 1/((k:ℝ)+1)^4 := by
  unfold baileyBorweinBradleyF baileyBorweinBradleyWeight
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, zero_add]
  rw [harmonicSquare_succ k, show harmonicSquare 0 = 0 by simp [harmonicSquare]]
  rw [Nat.factorial_succ k]
  push_cast
  field_simp
  ring

/-- The initial combined row gives a signed reciprocal fourth power series. -/
private lemma zetaFourF_zero_left (k : ℕ) :
    zetaFourF 0 k = (6*(-1)^k-1)/((k:ℝ)+1)^4 := by
  rw [zetaFourF, leshchinerF_zero_left, baileyBorweinBradleyF_zero_left]
  ring

/-- Group an even number of consecutive summands into adjacent pairs. -/
private lemma sum_range_two_mul_pair (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range (2*N), f k) = ∑ k ∈ range N, (f (2*k) + f (2*k+1)) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [show 2*(N+1)=2*N+1+1 by omega, sum_range_succ, sum_range_succ, hN, sum_range_succ]
    ring

/-- Summability of the reciprocal binomial fourth power series. -/
private lemma summable_binomialFourthTerm : Summable binomialFourthTerm := by
  have ha := summable_real_pSeries_succ (p := 4) (by norm_num)
  refine Summable.of_norm_bounded ha fun n => ?_
  have hc : (1 : ℝ) ≤ ((2*n+2).choose (n+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold binomialFourthTerm; positivity)]
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hc)

/-- Evaluate the limit of the initial row in terms of the fourth zeta series. -/
private lemma tendsto_zetaFour_initial_row :
    Tendsto (fun N => ∑ k ∈ range (2*N), zetaFourF 0 k) atTop
      (𝓝 ((17/4)*(∑' n : ℕ, 1/((n:ℝ)+1)^4))) := by
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)^4
  let K := ∑' n, a n
  have ha : Summable a := summable_real_pSeries_succ (by norm_num)
  have hindex : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    exact tendsto_atTop_mono (fun N => show N ≤ 2*N by omega) tendsto_id
  have hpair := ha.hasSum.tendsto_sum_nat.comp hindex
  have heven (n : ℕ) : a (2*n+1) = (1/16)*a n := by
    unfold a
    push_cast
    rw [show (2:ℝ)*n+1+1=2*((n:ℝ)+1) by ring, mul_pow]
    field_simp
    norm_num
  have hpair' :
      Tendsto (fun N => ∑ k ∈ range N, (a (2*k) + a (2*k+1))) atTop (𝓝 K) := by
    simpa only [Function.comp_def, sum_range_two_mul_pair] using hpair
  have h := (hpair'.const_mul 5).sub ((ha.hasSum.tendsto_sum_nat.const_mul 12).const_mul (1/16))
  have hlim : 5*K - 1/16*(12*K) = (17/4)*K := by ring
  rw [hlim] at h
  refine h.congr fun N => ?_
  rw [sum_range_two_mul_pair, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [zetaFourF_zero_left, zetaFourF_zero_left, show (-1:ℝ)^(2*k)=1 by rw [pow_mul]; norm_num,
    pow_succ (-1:ℝ) (2*k), show (-1:ℝ)^(2*k)=1 by rw [pow_mul]; norm_num]
  change 5*(a (2*k)+a (2*k+1))-1/16*(12*a k) = _
  have he : (1/16:ℝ)*(12*a k) = 12*a (2*k+1) := by rw [heven]; ring
  rw [he]
  dsimp only [a]
  ring

/-- Evaluate the reciprocal binomial fourth power sum via the fourth zeta series. -/
private lemma tsum_binomialFourthTerm_eq :
    (9 : ℝ) * (∑' n, binomialFourthTerm n) = (17/4)*(∑' n : ℕ, 1/((n:ℝ)+1)^4) := by
  have hindex : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ 2*N by omega) tendsto_id
  have h := (summable_binomialFourthTerm.hasSum.tendsto_sum_nat.comp hindex).const_mul 9
  have hcol :
      Tendsto (fun N => ∑ n ∈ range (2*N), zetaFourG n 0) atTop
        (𝓝 ((9:ℝ)*(∑' n, binomialFourthTerm n))) := by
    simpa only [Function.comp_def, zetaFourG_zero_right, ← mul_sum] using h
  have hs := (hcol.add (tendsto_zero_zetaFour_row.comp hindex)).sub
    (tendsto_zero_zetaFour_column.comp hindex)
  rw [add_zero, sub_zero] at hs
  have ht := hs.congr (fun N => (zetaFour_rectangle (2*N)).symm)
  exact tendsto_nhds_unique ht tendsto_zetaFour_initial_row

/-- DLMF 25.6.10: `ζ(4) = (36/17) ∑_{k≥1} 1/(k⁴ binom(2k, k))`. -/
@[dlmf 25.6.E10]
theorem hasSum_riemannZeta_four_central_binom :
    HasSum (fun k : ℕ => (36 / 17 : ℂ) /
        (((k : ℂ) + 1) ^ 4 * ((2 * k + 2).choose (k + 1) : ℂ))) (riemannZeta 4) := by
  let K : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^4
  have hsum : HasSum (fun n => (36/17:ℝ) * binomialFourthTerm n) K := by
    convert summable_binomialFourthTerm.hasSum.mul_left (36/17:ℝ) using 1
    have H := tsum_binomialFourthTerm_eq
    change (9:ℝ)*(∑' n, binomialFourthTerm n) = (17/4)*K at H
    linarith
  have hz : riemannZeta 4 = (K : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, cpow_natCast]
  rw [hz]
  convert (Complex.ofRealCLM.hasSum hsum) using 1
  · funext k
    simp only [binomialFourthTerm, ofRealCLM_apply]
    push_cast
    ring
  · simp

end


end DLMF.Zeta
