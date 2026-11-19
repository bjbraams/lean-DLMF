/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Connections.SimplePole
public import DLMFMathlib.Analysis.ODE.SimplePoleScaling
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Frobenius normalization in a large-parameter simple-pole equation

Olver, *Asymptotics and Special Functions*, Chapter 13, §§5–6,
pp. 487–491, synopsis O-13.03. The canonical solution is an actual
dilation of the unit-parameter Frobenius series, with its positive-real
parameter power and chosen residue logarithm explicit.
The coefficient recurrence has a quadratic majorant, so its actual power series
is analytic at the center. Mathlib's Taylor convergence theorem supplies the
analytic perturbation coefficients; the existing Frobenius convolution estimate
then gives all logarithmic approaches without a restriction on their arguments.
-/

public noncomputable section
open Complex Filter Set
open scoped Topology
namespace DLMF.AsymptoticApproximations.SimplePoleConnection

/-- The large-parameter recessive solution normalized like sqrt(zeta)*I_nu.
The logarithmic argument fixes the sheet; u is positive in all theorems. -/
@[expose]
def parameterRecessive (ν : ℝ) (ψ : ℂ → ℂ) (u : ℝ) (w : ℂ) : ℂ :=
  (u : ℂ)⁻¹ * recessive ν (ODE.SimplePoleScaling.perturbation ψ u)
    (w + 2 * Real.log u)

/-- The defining dilation of the actual Frobenius series. -/
theorem parameterRecessive_def (ν : ℝ) (ψ : ℂ → ℂ) (u : ℝ) (w : ℂ) :
    parameterRecessive ν ψ u w = (u : ℂ)⁻¹ *
      recessive ν (ODE.SimplePoleScaling.perturbation ψ u) (w + 2 * Real.log u) := rfl

/-- The normalized simple-pole coefficient series is analytic at the
regular-singular center. -/
theorem analyticAt_coefficient_sum {ν : ℝ} (hν : 0 ≤ ν) {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) :
    AnalyticAt ℂ (fun z : ℂ => ∑' n : ℕ, coefficient ν ψ n * z ^ n) 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : ‖(r : ℂ)‖ < R := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact half_lt_self hR
  let c := fun n : ℕ => iteratedDeriv n ψ 0 / n.factorial
  have hc : Summable (fun n => ‖c n‖ * r ^ n) := by
    -- Mathlib identifies the perturbation's Taylor coefficients on its analytic disc.
    have ht := (hasSum_taylorSeries_on_ball
      (f := ψ) (fun z hz => (hball hz).differentiableAt.differentiableWithinAt)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hrR)).summable.norm
    simp only [sub_zero, norm_smul, norm_inv, norm_natCast, norm_pow, norm_real,
      Real.norm_eq_abs, abs_of_pos hr] at ht
    convert ht using 1
    funext n
    simp only [c, norm_div, norm_natCast]
    ring
  let q : ℕ → ℂ := fun n => if n = 0 then 0 else -c (n - 1) - if n = 1 then 1 / 4 else 0
  have hq : Summable (fun n => ‖q n‖ * r ^ n) := by
    apply (summable_nat_add_iff 1).mp
    have hcs : Summable (fun n => ‖c n + if n = 0 then 1 / 4 else 0‖ * r ^ n) := by
      have hsing : Summable (fun n : ℕ =>
          (if n = 0 then (1 / 4 : ℂ) else 0) * (r : ℂ) ^ n) :=
        summable_of_ne_finset_zero (s := {0}) (by
          intro n hn
          simp only [Finset.mem_singleton] at hn
          simp [hn])
      have hcm : Summable (fun n => c n * (r : ℂ) ^ n) := by
        apply summable_norm_iff.mp
        simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
          abs_of_pos hr] using hc
      have hsum := hcm.add hsing
      simp only [← add_mul] at hsum
      simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] using hsum.norm
    convert hcs.mul_left r using 1
    funext n
    simp only [q, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.add_eq_right, sub_eq_add_neg, ← neg_add, norm_neg, pow_succ]
    ring
  have hden (n : ℕ) (_hn : 1 ≤ n) :
      (1 : ℝ) * (n : ℝ) ^ 2 ≤ ‖(n : ℂ) * ((n : ℂ) + ν)‖ := by
    rw [norm_mul, Complex.norm_natCast]
    have hnν : (n : ℝ) ≤ ‖(n : ℂ) + ν‖ := by
      calc
        (n : ℝ) ≤ ((n : ℂ) + ν).re := by simp only [add_re, natCast_re, ofReal_re]; linarith
        _ ≤ _ := re_le_norm _
    nlinarith [mul_le_mul_of_nonneg_left hnν (Nat.cast_nonneg (α := ℝ) n)]
  have hrec (n : ℕ) (hn : 1 ≤ n) :
      ((n : ℂ) * ((n : ℂ) + ν)) * coefficient ν ψ n =
        -∑ j ∈ Finset.range n, coefficient ν ψ j * q (n - j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hdn : ((k + 1 : ℂ) * (k + 1 + ν)) ≠ 0 := by
      have ha : (0 : ℝ) < k + 1 := by positivity
      have hb : (0 : ℝ) < k + 1 + ν := by positivity
      exact mul_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
    rw [coefficient_succ, Nat.cast_add_one, mul_div_cancel₀ _ hdn]
    rw [← Finset.sum_range_reflect]
    have hq' (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        q (k + 1 - (k + 1 - 1 - j)) = -c j - if j = 0 then 1 / 4 else 0 := by
      have h1 : k + 1 - (k + 1 - 1 - j) = j + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [h1]
      simp only [q, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.add_eq_right]
    simp_rw [← Finset.sum_neg_distrib]
    have he : (∑ j ∈ Finset.range (k + 1),
        -(coefficient ν ψ (k + 1 - 1 - j) * q (k + 1 - (k + 1 - 1 - j)))) =
        ∑ j ∈ Finset.range (k + 1), c j * coefficient ν ψ (k - j) +
          ∑ j ∈ Finset.range (k + 1), if j = 0 then coefficient ν ψ k / 4 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hq' j hj]
      simp only [Nat.add_sub_cancel_right]
      split_ifs with hj0
      · subst j
        simp only [Nat.sub_zero]
        ring
      · ring
    rw [he]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
    have hfin := Fin.sum_univ_eq_sum_range
      (fun j : ℕ => c j * coefficient ν ψ (k - j)) (k + 1)
    dsimp only [c] at hfin ⊢
    rw [hfin]
    ring
  obtain ⟨C, -, hbound⟩ := exists_pos_norm_le_div_pow_of_convolution_recurrence
    (p := fun _ => (0 : ℂ)) (q := q) (α := 0) (a := coefficient ν ψ)
    hr (by norm_num : (0 : ℝ) < 1) (by simp) (by simpa only [mul_zero, zero_add] using hq)
    hden (by simpa only [mul_zero, zero_add] using hrec)
  let p := FormalMultilinearSeries.ofScalars ℂ (coefficient ν ψ)
  have hp : 0 < p.radius := by
    have hg : Summable (fun n => C * ((r / 2) / r) ^ n) :=
      (summable_geometric_of_lt_one (by positivity)
        ((div_lt_one hr).mpr (half_lt_self hr))).mul_left C
    have hs : Summable (fun n => ‖coefficient ν ψ n‖ * (r / 2) ^ n) :=
      hg.of_nonneg_of_le (fun _ => by positivity) fun n => by
        calc
          ‖coefficient ν ψ n‖ * (r / 2) ^ n ≤ (C / r ^ n) * (r / 2) ^ n := by
            gcongr; exact hbound n
          _ = C * ((r / 2) / r) ^ n := by simp only [div_pow]; ring
    have hb : ENNReal.ofReal (r / 2) ≤ p.radius := by
      apply p.le_radius_of_summable_norm
      simpa only [p, FormalMultilinearSeries.ofScalars_norm,
        Real.coe_toNNReal _ (half_pos hr).le] using hs
    exact (ENNReal.ofReal_pos.mpr (half_pos hr)).trans_le hb
  have ha := (p.hasFPowerSeriesOnBall hp).analyticAt
  have he : p.sum = fun z => ∑' n : ℕ, coefficient ν ψ n * z ^ n := by
    exact FormalMultilinearSeries.ofScalarsSum_eq_tsum (coefficient ν ψ)
  rw [he] at ha
  exact ha

/-- On any logarithmic approach to the center, the actual recessive series has
its leading coefficient. -/
theorem tendsto_recessive_div_exp {ν : ℝ} (hν : 0 ≤ ν) {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) {ι : Type*} {l : Filter ι} {W : ι → ℂ}
    (hW : Tendsto (fun t => exp (W t)) l (𝓝 0)) :
    Tendsto (fun t => recessive ν ψ (W t) / exp (((1 + (ν : ℂ)) / 2) * W t))
      l (𝓝 (coefficient ν ψ 0)) := by
  have hzero : (∑' n : ℕ, coefficient ν ψ n * (0 : ℂ) ^ n) = coefficient ν ψ 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have ht := (analyticAt_coefficient_sum hν hψ).continuousAt.tendsto.comp hW
  rw [hzero] at ht
  convert ht using 1
  funext t
  dsimp only [recessive, Function.comp_def]
  field_simp

/-- The positive parameter dilation preserves the exact leading coefficient on
every logarithmic approach. -/
theorem tendsto_parameterRecessive_div_exp {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u)
    {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) {ι : Type*} {l : Filter ι} {W : ι → ℂ}
    (hW : Tendsto (fun t => exp (W t)) l (𝓝 0)) :
    Tendsto (fun t => parameterRecessive ν ψ u (W t) /
      exp (((1 + (ν : ℂ)) / 2) * W t)) l
        (𝓝 (((u / 2) ^ ν : ℝ) / Gamma ((ν : ℂ) + 1))) := by
  have hψs : AnalyticAt ℂ (ODE.SimplePoleScaling.perturbation ψ u) 0 := by
    exact (hψ.comp_of_eq (analyticAt_id.div_const) (by simp)).div_const
  have hshift : Tendsto (fun t => exp (W t + 2 * Real.log u)) l (𝓝 0) := by
    simp only [exp_add]
    simpa only [zero_mul] using hW.mul_const (exp (2 * Real.log u))
  have ht := (tendsto_recessive_div_exp hν hψs hshift).const_mul
    ((u : ℂ)⁻¹ * exp (((1 + (ν : ℂ)) / 2) * (2 * Real.log u)))
  have hC : (u : ℂ)⁻¹ * exp (((1 + (ν : ℂ)) / 2) * (2 * Real.log u)) *
      coefficient ν (ODE.SimplePoleScaling.perturbation ψ u) 0 =
        ((u / 2) ^ ν : ℝ) / Gamma ((ν : ℂ) + 1) := by
    have huE : (u : ℂ)⁻¹ = exp (-(Real.log u : ℂ)) := by
      rw [exp_neg, ← ofReal_exp, Real.exp_log hu]
    have h2 : (2 : ℂ) ^ (-(ν : ℂ)) = exp (-(ν : ℂ) * (Real.log 2 : ℂ)) := by
      rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      rw [← ofReal_ofNat, ← ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hpow : (((u / 2) ^ ν : ℝ) : ℂ) =
        exp ((ν : ℂ) * ((Real.log u : ℂ) - (Real.log 2 : ℂ))) := by
      rw [Real.rpow_def_of_pos (by positivity), ofReal_exp,
        Real.log_div hu.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      congr 1
      ring
    rw [coefficient_zero, huE, h2, hpow]
    simp only [← mul_div_assoc, ← exp_add]
    congr 2
    ring
  rw [hC] at ht
  convert ht using 1
  funext t
  dsimp only [parameterRecessive, recessive]
  rw [mul_add, exp_add]
  field_simp

/-- The canonical large-parameter solution has exactly the normalized leading
Frobenius coefficient, on every fixed logarithmic ray. Olver, Chapter 13, §5. -/
theorem tendsto_parameterRecessive_frobenius {ν R u : ℝ} (hν : 0 ≤ ν)
    (hR : 0 < R) (hu : 0 < u) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R)) (θ : ℝ) :
    Tendsto (fun x : ℝ => parameterRecessive ν ψ u (x + I * θ) /
      exp (((1 + (ν : ℂ)) / 2) * (x + I * θ))) atBot
        (𝓝 (((u / 2) ^ ν : ℝ) / Gamma ((ν : ℂ) + 1))) := by
  have he : Tendsto (fun x : ℝ => exp (x : ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero, ofReal_exp] using
      (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
  apply tendsto_parameterRecessive_div_exp hν hu (hψ 0 (Metric.mem_ball_self hR))
  simpa only [exp_add, zero_mul] using he.mul_const (exp (I * θ))

/-- Pulling the solution back with a chosen analytic coordinate and amplitude
retains the exact residue-logarithm normalization multiplier.
Olver, Chapter 13, §5, pp. 487–489. Here ell fixes log(4*F(z0)); the
local coordinate logarithm is supplied explicitly, so no principal-branch
substitution crosses the intrinsic cut. -/
theorem tendsto_physical_frobenius_normalizer
    {ν R u : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) (hu : 0 < u) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R))
    {ℓ : ℂ} {L amplitude : ℝ → ℂ}
    (hLlimit : Tendsto (fun x : ℝ => L x - (x : ℂ)) atBot (𝓝 ℓ))
    (hamp : Tendsto amplitude atBot (𝓝 (exp (-ℓ / 2)))) :
    Tendsto (fun x : ℝ => amplitude x * parameterRecessive ν ψ u (L x) /
      exp (((1 + (ν : ℂ)) / 2) * x)) atBot
        (𝓝 (exp ((ν : ℂ) * ℓ / 2) * ((u / 2) ^ ν : ℝ) /
          Gamma ((ν : ℂ) + 1))) := by
  have he : Tendsto (fun x : ℝ => exp (x : ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero, ofReal_exp] using
      (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
  have hLe : Tendsto (fun x => exp (L x)) atBot (𝓝 0) := by
    have ht := (Complex.continuous_exp.continuousAt.tendsto.comp hLlimit).mul he
    simpa only [Function.comp_def, mul_zero, ← exp_add, sub_add_cancel] using ht
  have hR := tendsto_parameterRecessive_div_exp hν hu (hψ 0 (Metric.mem_ball_self hR)) hLe
  have hE : Tendsto (fun x : ℝ => exp (((1 + (ν : ℂ)) / 2) * (L x - x)))
      atBot (𝓝 (exp (((1 + (ν : ℂ)) / 2) * ℓ))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hLlimit.const_mul _)
  have ht := (hamp.mul hE).mul hR
  have hC : (exp (-ℓ / 2) * exp (((1 + (ν : ℂ)) / 2) * ℓ)) *
      (((u / 2) ^ ν : ℝ) / Gamma ((ν : ℂ) + 1)) =
        exp ((ν : ℂ) * ℓ / 2) * ((u / 2) ^ ν : ℝ) / Gamma ((ν : ℂ) + 1) := by
    rw [← exp_add]
    have hh : -ℓ / 2 + (1 + (ν : ℂ)) / 2 * ℓ = (ν : ℂ) * ℓ / 2 := by ring
    rw [hh]
    ring
  rw [hC] at ht
  convert ht using 1
  funext x
  rw [mul_sub, exp_sub]
  field_simp

end DLMF.AsymptoticApproximations.SimplePoleConnection
