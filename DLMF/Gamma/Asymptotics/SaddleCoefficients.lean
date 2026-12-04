/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Asymptotics.SaddleCoordinates
public import Mathlib.RingTheory.PowerSeries.Basic
import DLMF.Core.AsymptoticCoefficients
import DLMF.Gamma.Asymptotics.SectorStirling
import DLMF.Core.SectorLimits
import DLMF.Gamma.Asymptotics.ScaledGammaSeries
import DLMFMathlib.Analysis.Asymptotics.LaplaceAnalyticMinimum
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Gaussian coefficients of the Gamma saddle inverse

The signed inverse coordinate for `t - log t - 1` identifies the actual Stirling
coefficients of scaled Gamma with its normalized odd Taylor derivatives. The
normalization is `g^(2n+1)(0) / (2^n n!)`, where `g` is the canonical real inverse
Gamma saddle map. This relates the scaled Gamma coefficients of DLMF 5.11 to the
inverse-coordinate coefficients used in DLMF 8.12.

The proof evaluates the normalized phase integral exactly, checks a positive gap
away from its unique minimum, and uses the supplied-chart Gaussian expansion.
Successive-limit uniqueness identifies every coefficient. Mathlib supplies analytic
Taylor coefficients, linear composition, the Gamma integral and its half-integer values.
The proved reciprocal scaled-Gamma expansion and asymptotic uniqueness give the
alternating Stirling convolution identity.

## Main results

* `Real.gammaSaddleInverse_phase`: the global quadratic phase identity.
* `Real.gammaSaddlePhase_gap`: positive phase gaps outside every neighborhood of one.
* `gammaScaled_eq_phase_integral`: the exact normalized positive-axis phase integral.
* `gammaStirlingCoeff_eq_gammaSaddleTaylor`: coefficients from a specified Taylor series.
* `gammaStirlingCoeff_eq_gammaSaddleInverse_iteratedDeriv`: the odd-derivative formula.
* `gammaStirlingSeries_mul_alternating_eq_one`: the formal reflected-series inverse.
* `sum_gammaStirlingCoeff_alternating`: every positive-degree convolution vanishes.
-/

public noncomputable section
open Complex MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
open DLMF.Core

namespace DLMF.Gamma
/-- The actual inverse saddle coordinate gives the quadratic Gamma phase globally. -/
theorem Real.gammaSaddleInverse_phase (u : ℝ) :
    Real.gammaSaddleInverse u - _root_.Real.log (Real.gammaSaddleInverse u) - 1 = u ^ 2 / 2 := by
  have hs := Real.gammaSaddleCoordinate_sq (Real.gammaSaddleInverse_spec u).1
  rw [(Real.gammaSaddleInverse_spec u).2.1] at hs
  linarith

/-- The Gamma phase has a positive uniform gap away from its unique minimum. -/
theorem Real.gammaSaddlePhase_gap {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 0 < x → ρ ≤ |x - 1| →
      η ≤ x - _root_.Real.log x - 1 := by
  let ε := min ρ (1 / 2)
  have hε : 0 < ε := lt_min hρ (by norm_num)
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  have hερ : ε ≤ ρ := min_le_left _ _
  have hleft : 0 < 1 - ε := by linarith
  have hright : 0 < 1 + ε := by linarith
  have hmono := Real.gammaSaddleCoordinate_strictMonoOn_bijOn.1
  have hneg : Real.gammaSaddleCoordinate (1 - ε) < 0 := by
    have h := hmono hleft (by norm_num : (0 : ℝ) < 1) (by linarith : 1 - ε < 1)
    simpa only [Real.gammaSaddleCoordinate_one] using h
  have hpos : 0 < Real.gammaSaddleCoordinate (1 + ε) := by
    have h := hmono (by norm_num : (0 : ℝ) < 1) hright (by linarith : 1 < 1 + ε)
    simpa only [Real.gammaSaddleCoordinate_one] using h
  refine ⟨min (Real.gammaSaddleCoordinate (1 - ε) ^ 2)
    (Real.gammaSaddleCoordinate (1 + ε) ^ 2) / 2, div_pos
      (lt_min (sq_pos_of_neg hneg) (sq_pos_of_pos hpos)) (by norm_num), ?_⟩
  intro x hx hdist
  have hs := Real.gammaSaddleCoordinate_sq hx
  have hd : x ≤ 1 - ε ∨ 1 + ε ≤ x := by
    rcases le_abs.mp (hερ.trans hdist) with h | h
    · right; linarith
    · left; linarith
  rcases hd with hl | hr
  · have hc := hmono.monotoneOn hx hleft hl
    have hm := min_le_left (Real.gammaSaddleCoordinate (1 - ε) ^ 2)
      (Real.gammaSaddleCoordinate (1 + ε) ^ 2)
    nlinarith
  · have hc := hmono.monotoneOn hright hx hr
    have hm := min_le_right (Real.gammaSaddleCoordinate (1 - ε) ^ 2)
      (Real.gammaSaddleCoordinate (1 + ε) ^ 2)
    nlinarith

/-- One exponential weight makes the Gamma phase absolutely integrable. -/
theorem Real.integrableOn_exp_neg_gammaSaddlePhase :
    IntegrableOn (fun x : ℝ => _root_.Real.exp (-(x - _root_.Real.log x - 1))) (Ioi 0) := by
  have hi := _root_.Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have hmul := hi.const_mul (_root_.Real.exp 1)
  apply IntegrableOn.congr_fun hmul _ measurableSet_Ioi
  intro x hx
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, _root_.Real.rpow_one]
  rw [show -(x - _root_.Real.log x - 1) = 1 + _root_.Real.log x - x by ring,
    _root_.Real.exp_sub, _root_.Real.exp_add, _root_.Real.exp_log hx,
    _root_.Real.exp_neg]
  ring
/-- The normalized Gamma phase integral is the actual scaled Gamma function. -/
theorem gammaScaled_eq_phase_integral {x : ℝ} (hx : 0 < x) :
    DLMF.Confluent.gammaScaled x = (x : ℂ) ^ (1 / 2 : ℂ) *
      ∫ t : ℝ in Ioi 0,
        Complex.exp (-(x : ℂ) * ((t - _root_.Real.log t - 1 : ℝ) : ℂ)) *
          ((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
  have hxz : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hkernel (t : ℝ) (ht : 0 < t) :
      Complex.exp (-(x : ℂ) * ((t - _root_.Real.log t - 1 : ℝ) : ℂ)) =
        Complex.exp (x : ℂ) * ((t : ℂ) ^ (x : ℂ) * Complex.exp (-(x * t : ℝ))) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le,
      ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring_nf
  have hI : (∫ t : ℝ in Ioi 0,
      Complex.exp (-(x : ℂ) * ((t - _root_.Real.log t - 1 : ℝ) : ℂ))) =
      Complex.exp (x : ℂ) * ((1 / (x : ℂ)) ^ ((x : ℂ) + 1) *
        Complex.Gamma ((x : ℂ) + 1)) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, Complex.exp (x : ℂ) *
          ((t : ℂ) ^ (x : ℂ) * Complex.exp (-(x * t : ℝ))) :=
        setIntegral_congr_fun measurableSet_Ioi hkernel
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        simpa only [add_sub_cancel_right, Complex.ofReal_mul] using
          Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (x : ℂ) + 1)
            (by simp only [add_re, ofReal_re, one_re]; linarith) hx
  have hfactor : (x : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (x : ℂ) /
      (x : ℂ) ^ ((x : ℂ) + 1) * (x : ℂ) =
        1 / Complex.exp (((x : ℂ) - 1 / 2) * Complex.log (x : ℂ) - x) := by
    calc
      _ = Complex.exp (x : ℂ) *
          ((x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (1 : ℂ) /
            (x : ℂ) ^ ((x : ℂ) + 1)) := by rw [cpow_one]; ring_nf
      _ = Complex.exp (x : ℂ) * (x : ℂ) ^ (-(x : ℂ) + 1 / 2) := by
        rw [← cpow_add _ _ hxz, ← cpow_sub _ _ hxz]
        congr 2
        ring_nf
      _ = _ := by
        rw [cpow_def_of_ne_zero hxz]
        simp only [one_div]
        rw [← exp_neg, ← exp_add]
        congr 1
        ring_nf
  rw [integral_mul_const, hI, Complex.Gamma_add_one (x : ℂ) hxz]
  simp only [one_div]
  rw [inv_cpow_ofReal_nonneg hx.le]
  calc
    _ = Complex.Gamma x / ((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
        (1 / Complex.exp (((x : ℂ) - 1 / 2) * Complex.log (x : ℂ) - x)) := by
      rw [DLMF.Confluent.gammaScaled]
      ring_nf
    _ = _ := by rw [← hfactor]; ring_nf

/-- The actual Stirling coefficients are the Gaussian moments of any power series
for the normalized inverse Gamma saddle density. -/
theorem gammaStirlingCoeff_eq_gammaSaddleTaylor
    {p : FormalMultilinearSeries ℝ ℝ ℂ}
    (hp : HasFPowerSeriesAt (fun s : ℝ =>
      deriv (fun y : ℝ => Real.gammaSaddleInverse (_root_.Real.sqrt 2 * y)) s •
        (((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ))⁻¹)) p 0) (n : ℕ) :
    DLMF.Confluent.gammaStirlingCoeff n =
      Complex.Gamma ((n : ℂ) + 1 / 2) * p.coeff (2 * n) := by
  let phase : ℝ → ℝ := fun t => t - _root_.Real.log t - 1
  let g : ℝ → ℝ := fun y => Real.gammaSaddleInverse (_root_.Real.sqrt 2 * y)
  let q : ℝ → ℂ := fun _ => ((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ))⁻¹
  have hg : AnalyticAt ℝ g 0 := Real.analyticAt_gammaSaddleInverse_zero.comp_of_eq
    (analyticAt_const.mul analyticAt_id) (by simp)
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    simpa only [mul_zero] using (Real.gammaSaddleInverse_spec 0).2.2
  have hgd : deriv g 0 = _root_.Real.sqrt 2 := by
    have hd := Real.hasDerivAt_gammaSaddleInverse_zero.comp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (_root_.Real.sqrt 2)) (by simp)
    simpa only [Function.comp_def, one_mul, mul_one, g, id_eq] using hd.deriv
  have hunit : ∀ᶠ y in 𝓝 (0 : ℝ), phase (g y) - phase 1 = y ^ 2 := by
    apply Eventually.of_forall
    intro y
    dsimp only [g, phase]
    simp only [_root_.Real.log_one, sub_zero, sub_self]
    rw [Real.gammaSaddleInverse_phase, mul_pow,
      _root_.Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hi : IntegrableOn (fun t : ℝ =>
      _root_.Real.exp (-(1 : ℝ) * (phase t - phase 1)) • q t) (Ioi 0) := by
    simpa only [IntegrableOn, phase, q, _root_.Real.log_one, sub_zero, sub_self, mul_one, one_mul,
      neg_sub, neg_mul] using Real.integrableOn_exp_neg_gammaSaddlePhase.smul_const
        (((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ))⁻¹)
  have hexp := Asymptotics.hasAsymptoticExpansion_integral_cexp_of_analytic_quadratic_chart
    (S := Ioi 0) (t := 1) measurableSet_Ioi (by fun_prop) hg hg0
    (by rw [hgd]; positivity) hunit hp (Ioi_mem_nhds (by norm_num))
    (fun ρ hρ => by
      simpa only [phase, Set.mem_Ioi, _root_.Real.log_one, sub_zero, sub_self] using
        Real.gammaSaddlePhase_gap hρ) hi 1 (by norm_num)
  have hreal := hexp.comp_tendsto
    (Asymptotics.tendsto_ofReal_atTop_sectorAtTop (δ := 1) le_rfl)
  have hpower : HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹)
      (PowerSeries.mk (fun k => Complex.Gamma ((k : ℂ) + 1 / 2) * p.coeff (2 * k)))
      (fun x : ℝ => DLMF.Confluent.gammaScaled x) := by
    have hs := hreal.congr_scale (ψ := fun k (x : ℝ) => ((x : ℂ)⁻¹) ^ k) (fun k =>
      Eventually.of_forall fun x => by
        dsimp only
        rw [cpow_neg, cpow_natCast, inv_pow])
    have hf := hs.congr' (g := fun x : ℝ => DLMF.Confluent.gammaScaled x) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simpa only [Function.comp_def, phase, q, _root_.Real.log_one, sub_zero, sub_self,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_zero] using
          (gammaScaled_eq_phase_integral hx).symm)
    simpa only [HasAsymptoticPowerSeries, PowerSeries.coeff_mk, smul_eq_mul] using hf
  simpa only [DLMF.Confluent.gammaStirlingCoeff, PowerSeries.coeff_mk] using
    DLMF.Core.asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries hpower n

/-- The normalized even Gaussian moments have the usual factorial coefficients. -/
theorem Real.Gamma_nat_add_half_normalized (n : ℕ) :
    _root_.Real.Gamma (n + 1 / 2) * _root_.Real.sqrt 2 ^ (2 * n + 1) /
      _root_.Real.sqrt (2 * _root_.Real.pi) =
        ((2 * n).factorial : ℝ) / (2 ^ n * n.factorial) := by
  have hs2 : 0 < _root_.Real.sqrt 2 := by positivity
  have hsp : 0 < _root_.Real.sqrt _root_.Real.pi := by positivity
  have hs : _root_.Real.sqrt (2 * _root_.Real.pi) =
      _root_.Real.sqrt 2 * _root_.Real.sqrt _root_.Real.pi :=
    _root_.Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, div_one, _root_.Real.Gamma_one_half_eq, hs]
    field_simp [hs2.ne', hsp.ne']
  | succ n ih =>
    have hcoef : _root_.Real.Gamma ((n + 1 : ℕ) + 1 / 2) *
        _root_.Real.sqrt 2 ^ (2 * (n + 1) + 1) /
          _root_.Real.sqrt (2 * _root_.Real.pi) =
        (2 * n + 1 : ℝ) * (_root_.Real.Gamma (n + 1 / 2) *
          _root_.Real.sqrt 2 ^ (2 * n + 1) / _root_.Real.sqrt (2 * _root_.Real.pi)) := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring]
      rw [_root_.Real.Gamma_add_one (by positivity)]
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add,
        _root_.Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hcoef, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    push_cast
    field_simp [hf]
    ring

/-- Stirling coefficients are the normalized odd derivatives of the actual inverse
Gamma saddle coordinate. -/
theorem gammaStirlingCoeff_eq_gammaSaddleInverse_iteratedDeriv (n : ℕ) :
    DLMF.Confluent.gammaStirlingCoeff n =
      ((iteratedDeriv (2 * n + 1) Real.gammaSaddleInverse 0 : ℝ) : ℂ) /
        (2 ^ n * n.factorial) := by
  let g : ℝ → ℝ := fun y => Real.gammaSaddleInverse (_root_.Real.sqrt 2 * y)
  let C : ℂ := ((2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ))⁻¹
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ C
  let q := FormalMultilinearSeries.ofScalars ℝ
    (fun m => iteratedDeriv m (deriv g) 0 / m.factorial)
  let p := L.compFormalMultilinearSeries q
  have hg : AnalyticAt ℝ g 0 := Real.analyticAt_gammaSaddleInverse_zero.comp_of_eq
    (analyticAt_const.mul analyticAt_id) (by simp)
  have hq : HasFPowerSeriesAt (deriv g) q 0 := hg.deriv.hasFPowerSeriesAt
  obtain ⟨r, hqr⟩ := hq
  have hp : HasFPowerSeriesAt (fun s => deriv g s • C) p 0 := by
    simpa only [Function.comp_def, L, ContinuousLinearMap.toSpanSingleton_apply] using
      (L.comp_hasFPowerSeriesOnBall hqr).hasFPowerSeriesAt
  have hγ := gammaStirlingCoeff_eq_gammaSaddleTaylor hp n
  have hcoef : p.coeff (2 * n) =
      (iteratedDeriv (2 * n + 1) g 0 / (2 * n).factorial : ℝ) • C := by
    calc
      _ = L (q.coeff (2 * n)) := rfl
      _ = _ := by
        simp only [q, FormalMultilinearSeries.coeff_ofScalars, L,
          ContinuousLinearMap.toSpanSingleton_apply, iteratedDeriv_succ']
  have hf : ContDiff ℝ (2 * n + 1) Real.gammaSaddleInverse := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.analyticAt_gammaSaddleInverse x).contDiffAt
  have hd : iteratedDeriv (2 * n + 1) g 0 =
      _root_.Real.sqrt 2 ^ (2 * n + 1) *
        iteratedDeriv (2 * n + 1) Real.gammaSaddleInverse 0 := by
    simpa only [g, mul_zero] using congrFun
      (iteratedDeriv_comp_const_mul hf (_root_.Real.sqrt 2)) 0
  have hS : (2 * _root_.Real.pi : ℂ) ^ (1 / 2 : ℂ) =
      (_root_.Real.sqrt (2 * _root_.Real.pi) : ℂ) := by
    rw [_root_.Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hnorm : Complex.Gamma ((n : ℂ) + 1 / 2) * C *
      (_root_.Real.sqrt 2 : ℂ) ^ (2 * n + 1) =
        ((2 * n).factorial : ℂ) / (2 ^ n * n.factorial) := by
    have he := congrArg Complex.ofReal (Real.Gamma_nat_add_half_normalized n)
    rw [show ((n : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal]
    dsimp only [C]
    rw [hS]
    push_cast at he
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he
  calc
    _ = (Complex.Gamma ((n : ℂ) + 1 / 2) * C *
          (_root_.Real.sqrt 2 : ℂ) ^ (2 * n + 1)) *
        ((iteratedDeriv (2 * n + 1) Real.gammaSaddleInverse (0 : ℝ) : ℝ) : ℂ) /
          (2 * n).factorial := by
      rw [hγ, hcoef, hd, Complex.real_smul]
      push_cast
      ring
    _ = _ := by
      rw [hnorm]
      have hf0 : ((2 * n).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
      field_simp [hf0]

/-- Reflection of the Stirling series gives its formal multiplicative inverse. -/
theorem gammaStirlingSeries_mul_alternating_eq_one :
    (PowerSeries.mk (fun n => (-1 : ℂ) ^ n * DLMF.Confluent.gammaStirlingCoeff n)) *
      PowerSeries.mk DLMF.Confluent.gammaStirlingCoeff = 1 := by
  rw [show DLMF.Confluent.gammaStirlingCoeff = stirlingG from
    funext gammaStirlingCoeff_eq_stirlingG]
  rw [mul_comm]
  have hw : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hne : ∃ᶠ x : ℝ in atTop, (x : ℂ)⁻¹ ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hi : HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹)
      (PowerSeries.mk (fun n => (-1 : ℂ) ^ n * stirlingG n))
      (fun x : ℝ => (scaledGamma x)⁻¹) := by
    have h := hasAsymptoticPowerSeries_inv_scaledGamma_sector
      (δ := _root_.Real.pi / 2) (by positivity) (by linarith [_root_.Real.pi_pos])
    have ht := DLMF.Core.tendsto_ofReal_atTop_sector
      (α := _root_.Real.pi - _root_.Real.pi / 2) (by linarith [_root_.Real.pi_pos])
    exact HasAsymptoticExpansion.comp_tendsto h ht
  have hp := HasAsymptoticPowerSeries.mul hw hasAsymptoticPowerSeries_scaledGamma_ofReal hi
  have hp1 := hp.congr' (g := fun _ : ℝ => (1 : ℂ)) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_inv_cancel₀ (by
      rw [scaledGamma_ofReal_eq_exp_binetIntegral hx]
      exact exp_ne_zero _))
  exact HasAsymptoticPowerSeries.unique hw hne hp1 (HasAsymptoticPowerSeries.one hw)

/-- Every positive-degree alternating convolution of Stirling coefficients vanishes. -/
theorem sum_gammaStirlingCoeff_alternating (n : ℕ) :
    (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * DLMF.Confluent.gammaStirlingCoeff k *
      DLMF.Confluent.gammaStirlingCoeff (n - k)) = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) gammaStirlingSeries_mul_alternating_eq_one
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using h
end DLMF.Gamma
