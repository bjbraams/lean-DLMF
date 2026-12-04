/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Inequalities
import DLMF.Gamma.VolterraAsymptotic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Volterra function and its logarithmic expansion

Olver, *Asymptotics and Special Functions*, Chapter 8, §11,
pp. 316–320. The Gamma integral defines an auxiliary
special function of positive real argument. Its Laplace transform includes the
boundary parameter a=0; the pole at p=1 supplies the separate exponential term.
The defining kernel is absolutely integrable above every real lower endpoint:
continuity of reciprocal Gamma handles finite intervals and DLMF 5.6.1 supplies
an exponential bound for the upper tail. TauCeti supplies continuity of reciprocal
Gamma at its poles and measurability of Gamma. Fubini and the real Gamma integral
evaluate the Laplace transform, retaining the lower endpoint `a = 0` through
almost-everywhere exclusion of the single exceptional Gamma parameter.

## Main results

* `DLMF.Gamma.Real.integrableOn_volterraKernel`: convergence for any real lower endpoint.
* `integrableOn_value`: convergence on the intended nonnegative-parameter domain.
* `integral_exp_mul_value`: the absolutely convergent transform for `p > 1`.
-/

public noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace DLMF.Gamma.Real

/-- The Gamma-integral kernel of the real Volterra function has an integrable
exponential bound for sufficiently large Gamma parameter, at every positive argument. -/
theorem exists_volterraKernel_exponential_bound {t : ℝ} (ht : 0 < t) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ v : ℝ, R ≤ v →
      |t ^ (v - 1) / _root_.Real.Gamma v| ≤ C * v * _root_.Real.exp (-v) := by
  let R := max 1 (_root_.Real.exp (_root_.Real.log t + 2))
  let C := (2 * _root_.Real.pi) ^ (-(1 / 2 : ℝ)) / t
  have hC : 0 < C := div_pos (_root_.Real.rpow_pos_of_pos (by positivity) _) ht
  refine ⟨R, C, le_max_left _ _, hC, ?_⟩
  intro v hv
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  have hlog : _root_.Real.log t + 2 ≤ _root_.Real.log v :=
    (_root_.Real.le_log_iff_exp_le hv0).mpr ((le_max_right _ _).trans hv)
  let K := (2 * _root_.Real.pi) ^ (-(1 / 2 : ℝ)) * v ^ (1 / 2 - v) * _root_.Real.exp v
  have hG : 0 < _root_.Real.Gamma v := _root_.Real.Gamma_pos_of_pos hv0
  have hrec : 1 / _root_.Real.Gamma v ≤ K := by
    apply (div_le_iff₀ hG).mpr
    exact (Gamma_stirling_bounds hv0).1.le
  have hexact : t ^ (v - 1) * K = C * v ^ (1 / 2 : ℝ) *
      _root_.Real.exp (v * (1 + _root_.Real.log t - _root_.Real.log v)) := by
    dsimp only [K, C]
    rw [_root_.Real.rpow_def_of_pos ht, _root_.Real.rpow_def_of_pos hv0,
      _root_.Real.rpow_def_of_pos hv0]
    have he : _root_.Real.exp (_root_.Real.log t * (v - 1)) *
        _root_.Real.exp (_root_.Real.log v * (1 / 2 - v)) * _root_.Real.exp v =
        _root_.Real.exp (-_root_.Real.log t) *
          _root_.Real.exp (_root_.Real.log v * (1 / 2)) *
          _root_.Real.exp (v * (1 + _root_.Real.log t - _root_.Real.log v)) := by
      rw [← _root_.Real.exp_add, ← _root_.Real.exp_add, ← _root_.Real.exp_add,
        ← _root_.Real.exp_add]
      congr 1
      ring
    have hti : t⁻¹ = _root_.Real.exp (-_root_.Real.log t) := by
      rw [_root_.Real.exp_neg, _root_.Real.exp_log ht]
    simp only [div_eq_mul_inv, one_mul, hti] at he ⊢
    linear_combination ((2 * _root_.Real.pi) ^ (-((2 : ℝ)⁻¹))) * he
  have hpow : v ^ (1 / 2 : ℝ) ≤ v := by
    simpa only [_root_.Real.rpow_one] using
      _root_.Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have he : _root_.Real.exp (v * (1 + _root_.Real.log t - _root_.Real.log v)) ≤
      _root_.Real.exp (-v) := _root_.Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_pos (div_pos (_root_.Real.rpow_pos_of_pos ht _) hG)]
  calc
    _ = t ^ (v - 1) * (1 / _root_.Real.Gamma v) := by ring
    _ ≤ t ^ (v - 1) * K := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = C * v ^ (1 / 2 : ℝ) *
        _root_.Real.exp (v * (1 + _root_.Real.log t - _root_.Real.log v)) := hexact
    _ ≤ C * v * _root_.Real.exp (-v) := by gcongr

/-- The real Volterra Gamma kernel is absolutely integrable above every real lower
endpoint for a positive argument. Continuity of reciprocal Gamma includes its poles. -/
theorem integrableOn_volterraKernel (a : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => t ^ (v - 1) / _root_.Real.Gamma v) (Ici a) := by
  have hc : Continuous (fun v : ℝ => t ^ (v - 1) / _root_.Real.Gamma v) := by
    simp only [div_eq_mul_inv]
    exact (by fun_prop : Continuous (fun v : ℝ => t ^ (v - 1))).mul
      _root_.Real.continuous_inv_Gamma
  obtain ⟨R, C, hR, -, hb⟩ := exists_volterraKernel_exponential_bound ht
  let B := max a R
  have hBR : R ≤ B := le_max_right _ _
  have hBa : a ≤ B := le_max_left _ _
  have hB0 : 0 < B := zero_lt_one.trans_le (hR.trans hBR)
  have hbi : IntegrableOn (fun v : ℝ => C * v * _root_.Real.exp (-v)) (Ici B) := by
    have hi := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).mono_set
      (show Ici B ⊆ Ioi (0 : ℝ) from fun v hv => hB0.trans_le hv)
    have hiC : IntegrableOn (fun v : ℝ => C * (v ^ 1 * _root_.Real.exp (-(1 * v))))
        (Ici B) := hi.const_mul C
    simpa only [pow_one, one_mul, mul_assoc] using hiC
  have htail : IntegrableOn (fun v : ℝ => t ^ (v - 1) / _root_.Real.Gamma v) (Ici B) := by
    apply hbi.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    simpa only [_root_.Real.norm_eq_abs] using hb v (hBR.trans hv)
  have he : Icc a B ∪ Ici B = Ici a := by
    ext v
    simp only [mem_union, mem_Icc, mem_Ici]
    constructor
    · rintro (⟨hav, _⟩ | hbv)
      · exact hav
      · exact hBa.trans hbv
    · intro hav
      exact (le_total v B).elim (fun hv => Or.inl ⟨hav, hv⟩) Or.inr
  have hi := (hc.integrableOn_Icc (a := a) (b := B)).union htail
  rw [he] at hi
  exact hi

end DLMF.Gamma.Real

namespace DLMF.Gamma.Volterra

/-- The Volterra function `V(a,t)` in Olver, Chapter 8, §11, pp. 316–320.
The intended domain is `a≥0,t>0`; the reciprocal Gamma is totalized at zero. -/
@[expose]
def value (a t : ℝ) : ℝ := ∫ v in Ici a, t ^ (v - 1) / Real.Gamma v

/-- The defining integral of the Volterra function. -/
theorem value_def (a t : ℝ) :
    value a t = ∫ v in Ici a, t ^ (v - 1) / Real.Gamma v := rfl

/-- The defining Volterra integral converges absolutely for every real lower endpoint
when the base is positive. -/
theorem integrableOn_value' {a t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => t ^ (v - 1) / Real.Gamma v) (Ici a) :=
  DLMF.Gamma.Real.integrableOn_volterraKernel a ht

/-- Absolute convergence of the defining Volterra integral. Olver §11. -/
theorem integrableOn_value {a t : ℝ} (_ha : 0 ≤ a) (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => t ^ (v - 1) / Real.Gamma v) (Ici a) :=
  integrableOn_value' ht

/-- The Volterra Laplace transform converges absolutely for `p>1` and equals
`p^(-a)/log p`. Olver, Chapter 8, §11, pp. 316–320. -/
theorem integral_exp_mul_value {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) :
    IntegrableOn (fun t => Real.exp (-p * t) * value a t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * value a t) = p ^ (-a) / Real.log p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlog : 0 < _root_.Real.log p := _root_.Real.log_pos hp
  let μ : Measure ℝ := volume.restrict (Ici a)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ × ℝ → ℝ := fun z => _root_.Real.exp (-p * z.2) *
    z.2 ^ (z.1 - 1) / _root_.Real.Gamma z.1
  -- TauCeti measurability of Gamma includes its totalized values at every pole.
  have hmeas : Measurable F := by dsimp only [F]; fun_prop
  have hinner {v : ℝ} (hv : 0 < v) :
      Integrable (fun t => F (v, t)) ν ∧ (∫ t, F (v, t) ∂ν) = p ^ (-v) := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (v - 1) * _root_.Real.exp (-(p * t)))
        (Ioi 0) := by
      simpa only [_root_.Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := v - 1) (b := p)
          (by linarith) zero_lt_one hp0)
    have hΓ : _root_.Real.Gamma v ≠ 0 := (_root_.Real.Gamma_pos_of_pos hv).ne'
    constructor
    · convert hi.div_const (_root_.Real.Gamma v) using 1
      funext t
      dsimp only [F]
      rw [neg_mul, mul_comm (_root_.Real.exp _)]
    · have he : (∫ t, F (v, t) ∂ν) =
          (∫ t in Ioi (0 : ℝ), t ^ (v - 1) * _root_.Real.exp (-(p * t))) /
            _root_.Real.Gamma v := by
        rw [← integral_div]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only [F]
        rw [neg_mul, mul_comm (_root_.Real.exp _)]
      rw [he, _root_.Real.integral_rpow_mul_exp_neg_mul_Ioi hv hp0,
        mul_div_cancel_right₀ _ hΓ, one_div, _root_.Real.inv_rpow hp0.le,
        ← _root_.Real.rpow_neg hp0.le]
  have houter : Integrable (fun v : ℝ => p ^ (-v)) μ ∧
      (∫ v, p ^ (-v) ∂μ) = p ^ (-a) / _root_.Real.log p := by
    have he (v : ℝ) : p ^ (-v) = _root_.Real.exp ((-_root_.Real.log p) * v) := by
      rw [_root_.Real.rpow_def_of_pos hp0]
      congr 1
      ring
    constructor
    · simp_rw [he]
      exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlog) a)
    · simp_rw [he]
      rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos hlog)]
      ring
  have hvAE : ∀ᵐ v ∂μ, 0 < v := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with v hv hv0
    exact lt_of_le_of_ne (ha.trans hv) (Ne.symm hv0)
  have hnorm {v : ℝ} (hv : 0 < v) : (∫ t, ‖F (v, t)‖ ∂ν) = p ^ (-v) := by
    rw [← (hinner hv).2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [_root_.Real.norm_eq_abs, abs_of_nonneg]
    dsimp only [F]
    exact div_nonneg (mul_nonneg (_root_.Real.exp_pos _).le
      (_root_.Real.rpow_pos_of_pos ht _).le) (_root_.Real.Gamma_pos_of_pos hv).le
  have hF : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨hvAE.mono (fun v hv => (hinner hv).1), ?_⟩
    exact houter.1.congr (hvAE.mono fun v hv => (hnorm hv).symm)
  have he (t : ℝ) : (∫ v, F (v, t) ∂μ) = _root_.Real.exp (-p * t) * value a t := by
    rw [value_def, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro v _
    dsimp only [F]
    ring
  refine ⟨by simpa only [IntegrableOn, he, ν] using hF.integral_prod_right, ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall he)]
  have hswap := integral_integral_swap (f := fun v t => F (v, t)) hF
  rw [← hswap]
  exact (integral_congr_ae (hvAE.mono fun v hv => (hinner hv).2)).trans houter.2

/-- The all-orders logarithmic expansion after the exponential residue has been
removed. Olver, Chapter 8, §11, pp. 316–320. -/
theorem isBigO_sub_exp_add_sum {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (fun t : ℝ => value a t - Real.exp t + t ^ (a - 1) *
      ∑ s ∈ Finset.range N, (-1 : ℝ) ^ s *
        iteratedDeriv s (fun v : ℝ => (Real.Gamma v)⁻¹) a / (Real.log t) ^ (s + 1))
      =O[atTop] (fun t : ℝ => t ^ (a - 1) / (Real.log t) ^ (N + 1)) := by
  obtain ⟨C, hC⟩ := VolterraHankel.exists_logarithmic_remainder_bound a N
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht₀ := zero_lt_one.trans ht
  have hlog := _root_.Real.log_pos ht
  have h := congrArg Complex.re
    (VolterraHankel.integral_sub_exp_eq_contour a t ht (integrableOn_value ha ht₀))
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← value_def] at h
  change ‖value a t - _root_.Real.exp t + t ^ (a - 1) *
    (∑ s ∈ Finset.range N, (-1 : ℝ) ^ s *
      iteratedDeriv s (fun v => (_root_.Real.Gamma v)⁻¹) a / _root_.Real.log t ^ (s + 1))‖ ≤
    C * ‖t ^ (a - 1) / _root_.Real.log t ^ (N + 1)‖
  have hnorm : ‖t ^ (a - 1) / _root_.Real.log t ^ (N + 1)‖ =
      t ^ (a - 1) / _root_.Real.log t ^ (N + 1) := by
    rw [_root_.Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h, ← mul_add, _root_.Real.norm_eq_abs, abs_mul,
    abs_of_pos (_root_.Real.rpow_pos_of_pos ht₀ _), hnorm]
  calc
    _ ≤ t ^ (a - 1) * (C / _root_.Real.log t ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left (hC (_root_.Real.log t) hlog) (by positivity)
    _ = _ := by ring

end DLMF.Gamma.Volterra
