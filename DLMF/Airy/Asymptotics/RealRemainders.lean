/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
public import DLMF.Airy.Bessel
public import DLMF.Airy.StieltjesForm
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Airy.Relations.BesselIJRepresentations
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.BasicProperties.Continuity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Analytic.Binomial
import DLMF.Airy.Basic.Properties
import DLMF.Airy.Asymptotics.BinomialRemainders

/-!
# Stieltjes bounds for the Airy remainders

Stieltjes ray representations give the bounds of DLMF 9.7.17 for `Ai` in `|arg z| < 2π/3`, and
a sharp Gamma inequality supplies the last sector. The binomial remainders and the real-axis
bounds of DLMF §9.7(iii) live in `DLMF.Airy.Asymptotics.BinomialRemainders`.

## Main definitions

* `StieltjesBounds.p`, `StieltjesBounds.q`: the products `(1/6)_N (5/6)_N` and the auxiliary
  sequence behind the sharp Gamma inequality.

## Main results

* `StieltjesBounds.F_eq`: the normalized `Ai` as a rotated Laplace integral.
* `StieltjesBounds.ai_remainder`, `StieltjesBounds.ai_le_rayMultiplier`,
  `StieltjesBounds.ai_le_chi`: the `Ai`
  remainder as a ray remainder and its bounds in `|arg z| < 2π/3`.
* `StieltjesBounds.gamma_inequality`: the sharp Gamma inequality `(N/(2e))^N ≤ √(2π(N+1/6)) u_N`
  behind the last sector of DLMF 9.7.17.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### Real-axis error bounds (DLMF §9.7(iii), 9.7.15)

On the positive axis the normalized `Ai` and `Ai'` are Laplace integrals
`(2ζ)^a Γ(a)⁻¹ ∫₀^∞ e^{-2ζr} r^{a-1} (1+r)^β dr` with `(a, β) = (5/6, -1/6)`, `(7/6, 1/6)`.
The binomial remainder of `(1+r)^β` after `N ≥ β` terms lies between `0` and the first
neglected term, which gives the classical enveloping property of the expansions.
-/

/-! ### The σ = 1/6 Stieltjes form of `Ai` and Olver's error bounds

Via the Kummer transformation, `Ai` is a Laplace integral of `t^{-5/6}(1+t)^{-5/6}`. Rotating to
the ray `θ = -(3/2) arg z` makes the damping `|2ζ|` real; the Stieltjes–Euler form of
`(1+t)^{-5/6}` (`DLMF.Airy.StieltjesForm`) then bounds the remainder by `M_θ` and by `χ + 1`
times the first neglected term (DLMF 9.7.17 for `|arg z| < 2π/3`). -/

/-- `s^{-2/3} = exp(-(2/3)(log 2 + L))` for `|arg z| < 2π/3`. -/
theorem StieltjesBounds.two_zeta_cpow {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3) (c : ℂ) :
    (2 * airyZetaComplex z) ^ c = exp (c * (log 2 + airyLogZeta z)) := by
  rw [← exp_log_two_add_airyLogZeta hz, cpow_def_of_ne_zero (exp_ne_zero _), log_exp, mul_comm]
  · rw [im_log_two_add_airyLogZeta]; linarith [abs_lt.mp harg, Real.pi_pos]
  · rw [im_log_two_add_airyLogZeta]; linarith [abs_lt.mp harg, Real.pi_pos]

/-- The σ = 1/6 anchor: Tricomi's integral for `U(1/6, 1/3, 2ζ)` on `|arg z| < π/3`. -/
theorem StieltjesBounds.airyAi_anchor {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < π / 3) :
    airyAi z = ((3 : ℂ) ^ (-1 / 6 : ℂ) * exp (-(2 / 3) * log 2) / Real.sqrt π) *
      exp (0 * airyLogZeta z - airyZetaComplex z) * (1 / Gamma ((1 / 6 : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex z * t)) *
          RotatedExpansions.kernel (1 / 6) (-5 / 6) t) := by
  have hs0 : 2 * airyZetaComplex z ≠ 0 := by
    rw [← exp_log_two_add_airyLogZeta hz]; exact exp_ne_zero _
  rw [airyAi_eq_kummerU hz (harg.trans (by linarith [Real.pi_pos])),
    kummerU_kummer_transform_all _ _ hs0,
    kummerU_laplace (by norm_num) (RotatedExpansions.re_two_zeta_pos hz harg),
    StieltjesBounds.two_zeta_cpow hz (harg.trans (by linarith [Real.pi_pos]))]
  have hG : Gamma ((1 / 6 : ℝ) : ℂ) = Gamma (5 / 6 - 5 / 3 + 1) := by push_cast; ring_nf
  have hI : ∀ t : ℝ, Complex.exp (-(2 * airyZetaComplex z) * t) *
      (t : ℂ) ^ ((5 / 6 : ℂ) - 5 / 3 + 1 - 1) * (1 + (t : ℂ)) ^ ((2 - 5 / 3 : ℂ) -
        (5 / 6 - 5 / 3 + 1) - 1) = Complex.exp (-(2 * airyZetaComplex z * t)) *
        RotatedExpansions.kernel (1 / 6) (-5 / 6) t := by
    intro t
    simp only [RotatedExpansions.kernel]
    rw [show (((1 / 6 : ℝ) : ℂ) - 1) = 5 / 6 - 5 / 3 + 1 - 1 by push_cast; ring,
      show (((-5 / 6 : ℝ)) : ℂ) = (2 - 5 / 3 : ℂ) - (5 / 6 - 5 / 3 + 1) - 1 by push_cast; ring]
    ring_nf
  simp_rw [hI, hG]
  have hE : exp (2 / 3 * airyLogZeta z - airyZetaComplex z) *
      exp ((1 - 5 / 3) * (log 2 + airyLogZeta z)) =
      exp (-(2 / 3) * log 2) * exp (0 * airyLogZeta z - airyZetaComplex z) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  linear_combination ((3 : ℂ) ^ (-1 / 6 : ℂ) / Real.sqrt π * (1 / Gamma (5 / 6 - 5 / 3 + 1) *
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex z * t)) *
      RotatedExpansions.kernel (1 / 6) (-5 / 6) t)) * hE

/-- `2 · 3^{-1/6} 2^{-2/3} z^{1/4} = exp((1/6)(log 2 + L))`. -/
theorem StieltjesBounds.norm_const {z : ℂ} (hz : z ≠ 0) :
    2 * ((3 : ℂ) ^ (-1 / 6 : ℂ) * exp (-(2 / 3) * log 2)) * z ^ (1 / 4 : ℂ) =
      exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) := by
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), airyLogZeta,
    log_two_thirds]
  calc 2 * (exp (log 3 * (-1 / 6)) * exp (-(2 / 3) * log 2)) * exp (log z * (1 / 4))
      = exp (log 2) * (exp (log 3 * (-1 / 6)) * exp (-(2 / 3) * log 2)) *
          exp (log z * (1 / 4)) := by rw [exp_log two_ne_zero]
    _ = _ := by simp only [← exp_add]; congr 1; ring

/-- **The normalized `Ai` as a rotated σ = 1/6 Laplace integral**, for `|θ| < π` and
`|(3/2) arg z + θ| < π/2`. -/
theorem StieltjesBounds.F_eq {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π)
    (hzθ : |3 / 2 * arg z + θ| < π / 2) :
    airyAi z / airyPrefactor .ai z = exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
      (1 / Gamma ((1 / 6 : ℝ) : ℂ) * (exp (θ * I) *
        RotatedExpansions.laplace (1 / 6) (-5 / 6) θ (exp (log 2 + airyLogZeta z + θ * I)))) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  rw [RotatedExpansions.eq_of_anchor differentiable_airyAi _ _ (1 / 6) (-5 / 6) (by norm_num)
    (fun w hw harg => StieltjesBounds.airyAi_anchor hw harg) hθ hz hzθ,
        ← StieltjesBounds.norm_const hz]
  simp only [airyPrefactor]
  generalize RotatedExpansions.laplace (1 / 6) (-5 / 6) θ (exp (log 2 + airyLogZeta z + θ * I)) = K
  generalize (3 : ℂ) ^ (-1 / 6 : ℂ) * exp (-(2 / 3) * log 2) = A
  have hG : Gamma ((1 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  rw [exp_sub, zero_mul, Complex.exp_zero]
  have hE : exp (airyZetaComplex z) * exp (-airyZetaComplex z) = 1 := by
    rw [← exp_add]; simp
  field_simp
  linear_combination (-(A * K)) * hE

/-- Real Gamma ratio as a rising factorial. -/
theorem StieltjesBounds.gamma_ratio_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + n) / Real.Gamma x = (ascPochhammer ℝ n).eval x := by
  have h := RotatedExpansions.gamma_ratio n hx
  rw [← ofReal_natCast, ← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← ofReal_div] at h
  rw [add_comm]; exact_mod_cast h

/-- The σ = 1/6 coefficients: `c_k(5/6) Γ(k+1/6)/Γ(1/6) = (-1)^k u_k 2^k`. -/
theorem StieltjesBounds.coeff_ai (k : ℕ) :
    StieltjesBounds.coeff (5 / 6) k * Real.Gamma (1 / 6 + k) / Real.Gamma (1 / 6) =
      (-1) ^ k * airyU k * 2 ^ k := by
  have h1 := StieltjesBounds.gamma_ratio_real k (x := 5 / 6) (by norm_num)
  have h2 := StieltjesBounds.gamma_ratio_real k (x := 1 / 6) (by norm_num)
  have g1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have g2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
  rw [div_eq_iff g1.ne'] at h1
  rw [div_eq_iff g2.ne'] at h2
  simp only [StieltjesBounds.coeff, airyU]
  rw [h1, mul_div_assoc, h2, Real.Gamma_nat_eq_factorial]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

/-- On `θ = -(3/2) arg z` the damping `2ζ e^{iθ}` is the real number `|2ζ|`. -/
theorem StieltjesBounds.W_real (z : ℂ) :
    exp (log 2 + airyLogZeta z + ((-(3 / 2 * arg z) : ℝ) : ℂ) * I) =
      ((Real.exp (log 2 + airyLogZeta z).re : ℝ) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  have h := im_log_two_add_airyLogZeta z
  simp only [add_im] at h
  apply Complex.ext
  · simp
  · simp [h]

/-- The rotated Laplace integral of `t^{-5/6}(1+t)^{-5/6}` is the ray integral
`StieltjesBounds.laplaceIntegral`.
-/
theorem StieltjesBounds.laplace_eq (θ W : ℝ) :
    RotatedExpansions.laplace (1 / 6) (-5 / 6) θ (W : ℂ) =
        StieltjesBounds.laplaceIntegral (1 / 6) (5 / 6) θ W := by
  unfold RotatedExpansions.laplace StieltjesBounds.laplaceIntegral RotatedExpansions.kernel
  congr 1; funext r
  rw [smul_eq_mul]; push_cast; ring_nf

/-- Integrability of `e^{-Wr} t^{-5/6} (1+t)^{-5/6}`, `t = r e^{iθ}`, for `|θ| < π`. -/
theorem StieltjesBounds.integrable_kernel {θ W : ℝ} (hθ : |θ| < π) (hW : 0 < W) :
    IntegrableOn (fun r : ℝ => Complex.exp (-(W * r)) *
      (((r : ℂ) * exp (θ * I)) ^ (((1 / 6 : ℝ) : ℂ) - 1) *
        (1 + (r : ℂ) * exp (θ * I)) ^ (-((5 / 6 : ℝ) : ℂ)))) (Ioi 0) := by
  have h := RotatedExpansions.integrableOn (1 / 6) (-5 / 6) (by norm_num) hθ hW
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [RotatedExpansions.kernel, Complex.real_smul, ofReal_exp]
  push_cast; ring_nf

/-- **Ai remainder as a ray remainder.** -/
theorem StieltjesBounds.ai_remainder {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3) (N : ℕ) :
    airyRemainder .ai N z = exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
        (1 / Gamma ((1 / 6 : ℝ) : ℂ)) * exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) *
      (StieltjesBounds.laplaceIntegral (1 / 6) (5 / 6) (-(3 / 2 * arg z)) (Real.exp (log 2 +
        airyLogZeta z).re) -
        ∑ k ∈ Finset.range N, StieltjesBounds.expansionTerm (1 / 6) (5 / 6) (-(3 / 2 * arg z))
          (Real.exp (log 2 + airyLogZeta z).re) k) ∧
    ∀ k : ℕ, airyExpansionCoeff .ai k / airyZetaComplex z ^ k =
      exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
        (1 / Gamma ((1 / 6 : ℝ) : ℂ)) * exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) *
      StieltjesBounds.expansionTerm (1 / 6) (5 / 6) (-(3 / 2 * arg z))
          (Real.exp (log 2 + airyLogZeta z).re) k := by
  set θ : ℝ := -(3 / 2 * arg z) with hθdef
  set ℓ := log 2 + airyLogZeta z with hℓdef
  set W : ℝ := Real.exp ℓ.re with hWdef
  have hθ : |θ| < π := by
    rw [hθdef, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hzθ : |3 / 2 * arg z + θ| < π / 2 := by
    rw [hθdef, add_neg_cancel, abs_zero]; positivity
  have hF := StieltjesBounds.F_eq hz hθ hzθ
  rw [StieltjesBounds.W_real, StieltjesBounds.laplace_eq] at hF
  have hG : Gamma ((1 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hcT : ∀ k : ℕ, airyExpansionCoeff .ai k / airyZetaComplex z ^ k =
      exp ((1 / 6 : ℂ) * ℓ) * (1 / Gamma ((1 / 6 : ℝ) : ℂ)) * exp (θ * I) *
        StieltjesBounds.expansionTerm (1 / 6) (5 / 6) θ W k := by
    intro k
    have hℓ : ℓ = (ℓ.re : ℂ) + ((-θ : ℝ) : ℂ) * I := by
      have h := im_log_two_add_airyLogZeta z
      simp only [add_im] at h
      apply Complex.ext
      · simp
      · simp [hℓdef, hθdef, h]
    have hWc : (W : ℂ) ^ (-(((1 / 6 : ℝ) : ℂ) + k)) =
        exp (-(((1 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) := by
      rw [hWdef, ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos])
        (by simp [Real.pi_pos.le]), mul_comm]
    have hζ : airyZetaComplex z = exp ℓ / 2 := by
      rw [hℓdef, exp_log_two_add_airyLogZeta hz]; ring
    have hc := StieltjesBounds.coeff_ai k
    have hgk : Gamma (((1 / 6 : ℝ) : ℂ) + k) = ((Real.Gamma (1 / 6 + k) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hg0 : Gamma ((1 / 6 : ℝ) : ℂ) = ((Real.Gamma (1 / 6) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
    have hc' : ((-1 : ℂ) ^ k * (airyU k : ℂ)) = (StieltjesBounds.coeff (5 / 6) k : ℂ) *
        Gamma (((1 / 6 : ℝ) : ℂ) + k) / Gamma ((1 / 6 : ℝ) : ℂ) / 2 ^ k := by
      rw [hgk, hg0]
      have : ((StieltjesBounds.coeff (5 / 6) k * Real.Gamma (1 / 6 + k) /
          Real.Gamma (1 / 6) : ℝ) : ℂ) =
          (((-1) ^ k * airyU k * 2 ^ k : ℝ) : ℂ) := by rw [hc]
      push_cast at this
      rw [this]; field_simp
    have key : exp ((1 / 6 : ℂ) * ℓ) * exp (θ * I) * exp (θ * I * (((1 / 6 : ℝ) : ℂ) - 1 + k)) *
        exp (-(((1 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) * exp (k * ℓ) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
      convert exp_zero using 2
      generalize ℓ.re = R at hℓ ⊢
      rw [hℓ]; push_cast; ring
    simp only [airyExpansionCoeff, StieltjesBounds.expansionTerm]
    rw [hc', hWc, hζ, div_pow, ← Complex.exp_nat_mul]
    generalize exp ((1 / 6 : ℂ) * ℓ) = E1 at key ⊢
    generalize exp (θ * I) = E2 at key ⊢
    generalize exp (θ * I * (((1 / 6 : ℝ) : ℂ) - 1 + k)) = E3 at key ⊢
    generalize exp (-(((1 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) = E4 at key ⊢
    have hE5 : exp (k * ℓ) ≠ 0 := exp_ne_zero _
    generalize exp (k * ℓ) = E5 at key hE5 ⊢
    field_simp
    linear_combination (-((StieltjesBounds.coeff (5 / 6) k : ℂ) *
        Gamma (((1 / 6 : ℝ) : ℂ) + k))) * key
  refine ⟨?_, hcT⟩
  rw [airyRemainder, airyFunction, hF, airyExponentialSum]
  simp_rw [hcT]
  rw [← Finset.mul_sum]
  ring

/-- `|(3/2) arg z| < π` for `|arg z| < 2π/3`. -/
theorem StieltjesBounds.theta_lt {z : ℂ} (harg : |arg z| < 2 * π / 3) : |-(3 / 2 * arg z)| < π := by
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith

/-- The `M_θ` bound for Ai on `|arg z| < 2π/3`. -/
theorem StieltjesBounds.ai_le_rayMultiplier {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3) (N :
    ℕ) :
    ‖airyRemainder .ai N z‖ ≤ StieltjesBounds.rayMultiplier (-(3 / 2 * arg z)) *
      ‖airyExpansionCoeff .ai N / airyZetaComplex z ^ N‖ := by
  obtain ⟨h1, h2⟩ := StieltjesBounds.ai_remainder hz harg N
  rw [h1, h2]
  generalize exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) * (1 / Gamma ((1 / 6 : ℝ) : ℂ)) *
    exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) = c
  rw [norm_mul, norm_mul]
  have hW : 0 < Real.exp (log 2 + airyLogZeta z).re := Real.exp_pos _
  have hb := StieltjesBounds.remainder_le_rayMultiplier (a := 5 / 6) (b := 1 / 6) (by norm_num)
      (by norm_num) (by norm_num)
    hW (StieltjesBounds.theta_lt harg) N
        (StieltjesBounds.integrable_kernel (StieltjesBounds.theta_lt harg) hW)
  calc _ ≤ ‖_‖ * (StieltjesBounds.rayMultiplier (-(3 / 2 * arg z)) *
         ‖StieltjesBounds.expansionTerm (1 / 6) (5 / 6) (-(3 / 2 * arg z))
        (Real.exp (log 2 + airyLogZeta z).re) N‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

/-- The `χ + 1` bound for Ai on `|arg z| < 2π/3`, `arg z ≠ 0`. -/
theorem StieltjesBounds.ai_le_chi {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3)
    (hsin : Real.sin (3 * arg z / 2) ≠ 0) (N : ℕ) :
    ‖airyRemainder .ai N z‖ ≤ (airyChi (N + 1 / 6) + 1) *
      ‖airyExpansionCoeff .ai N / airyZetaComplex z ^ N‖ := by
  obtain ⟨h1, h2⟩ := StieltjesBounds.ai_remainder hz harg N
  rw [h1, h2]
  generalize exp ((1 / 6 : ℂ) * (log 2 + airyLogZeta z)) * (1 / Gamma ((1 / 6 : ℝ) : ℂ)) *
    exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) = c
  rw [norm_mul, norm_mul]
  have hW : 0 < Real.exp (log 2 + airyLogZeta z).re := Real.exp_pos _
  have hs : Real.sin (-(3 / 2 * arg z)) ≠ 0 := by
    rw [Real.sin_neg, neg_ne_zero, show 3 / 2 * arg z = 3 * arg z / 2 by ring]; exact hsin
  have hb := StieltjesBounds.remainder_le_chi (a := 5 / 6) (b := 1 / 6) (by norm_num)
      (by norm_num) (by norm_num)
    hW (StieltjesBounds.theta_lt harg) hs N
        (StieltjesBounds.integrable_kernel (StieltjesBounds.theta_lt harg) hW)
  rw [show StieltjesBounds.chi (1 / 6 + N) = airyChi (N + 1 / 6) by rw [add_comm]; rfl] at hb
  calc _ ≤ ‖_‖ * ((airyChi (N + 1 / 6) + 1) * ‖StieltjesBounds.expansionTerm (1 / 6) (5 / 6) (-(3 /
    2 * arg z))
        (Real.exp (log 2 + airyLogZeta z).re) N‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

/-! ### A sharp Gamma inequality for the last sector of 9.7.17

`(N/(2e))^N ≤ √(2π(N+1/6)) u_N` for all `N`. With `q_N` the logarithm of the ratio, `q_N → 0` by
Binet's formula and `q_{N+1} ≤ q_N` for `N ≥ 6` by a fourth-order bound for `log(1+x)`; the
cases `N ≤ 5` are checked from `e > 2.7182818283` and `π > 3.141592`. -/

/-- `p_N = (1/6)_N (5/6)_N`. -/
@[expose]
def StieltjesBounds.p (N : ℕ) : ℝ := (ascPochhammer ℝ N).eval (1 / 6) *
    (ascPochhammer ℝ N).eval (5 / 6)

/-- The defining equation of `p`. -/
theorem StieltjesBounds.p_def (N : ℕ) :
    StieltjesBounds.p N = (ascPochhammer ℝ N).eval (1 / 6) * (ascPochhammer ℝ N).eval (5 / 6) := rfl

/-- `p_N > 0`. -/
theorem StieltjesBounds.p_pos (N : ℕ) : 0 < StieltjesBounds.p N :=
  mul_pos (ascPochhammer_pos N _ (by norm_num)) (ascPochhammer_pos N _ (by norm_num))

/-- `p_{N+1} = p_N (N + 1/6)(N + 5/6)`. -/
theorem StieltjesBounds.p_succ (N : ℕ) : StieltjesBounds.p (N + 1) = StieltjesBounds.p N *
    ((N + 1 / 6) * (N + 5 / 6)) := by
  simp only [StieltjesBounds.p, ascPochhammer_succ_eval]; ring

/-- `log(√(2π(N+1/6)) p_N e^N / (N^N N!))`. -/
@[expose]
def StieltjesBounds.q (N : ℕ) : ℝ :=
  Real.log (2 * π * (N + 1 / 6)) / 2 + Real.log (StieltjesBounds.p N) - N * Real.log N + N -
    Real.log N.factorial

/-- `log(1+x) ≥ x - x²/2 + x³/3 - x⁴/4` for `0 ≤ x ≤ 1/6`. -/
theorem StieltjesBounds.log_lower {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 6) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
      (by rw [abs_neg, abs_of_nonneg hx0]; linarith) 5
  rw [abs_neg, abs_of_nonneg hx0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h1 := (abs_le.mp h).1
  have h2 : x ^ 6 / (1 - x) ≤ x ^ 5 / 5 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ x ^ 5 := pow_nonneg hx0 5
    nlinarith
  norm_num at h1
  nlinarith

/-- The polynomial inequality behind the monotonicity of `q`. -/
theorem StieltjesBounds.poly {N : ℝ} (hN : 4 ≤ N) :
    (N + 7 / 6) * (N + 1 / 6) * (N + 5 / 6) ^ 2 ≤
      N * (N + 1) ^ 3 * (1 + (1 / (6 * N ^ 2) - 1 / (6 * N ^ 3) - 1 / (4 * N ^ 4))) := by
  have hN0 : 0 < N := by linarith
  have key : 0 ≤ 72 * N ^ 5 + 108 * N ^ 4 - 499 * N ^ 3 - 1404 * N ^ 2 - 1188 * N - 324 := by
    obtain ⟨t, rfl⟩ : ∃ t, N = t + 4 := ⟨N - 4, by ring⟩
    have ht : 0 ≤ t := by linarith
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
  rw [← sub_nonneg]
  have : N * (N + 1) ^ 3 * (1 + (1 / (6 * N ^ 2) - 1 / (6 * N ^ 3) - 1 / (4 * N ^ 4))) -
      (N + 7 / 6) * (N + 1 / 6) * (N + 5 / 6) ^ 2 =
      (72 * N ^ 5 + 108 * N ^ 4 - 499 * N ^ 3 - 1404 * N ^ 2 - 1188 * N - 324) /
        (1296 * N ^ 3) := by
    field_simp; ring
  rw [this]; positivity

/-- `q_{N+1} ≤ q_N` for `N ≥ 6`. -/
theorem StieltjesBounds.q_succ_le {N : ℕ} (hN : 6 ≤ N) : StieltjesBounds.q (N + 1) ≤
    StieltjesBounds.q N := by
  have hN' : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := 1 / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hx6 : x ≤ 1 / 6 := by rw [hx];
                             exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have hL := StieltjesBounds.log_lower hx0 hx6
  have hlog1 : Real.log (N + 1) = Real.log N + Real.log (1 + x) := by
    rw [← Real.log_mul hN0.ne' (by positivity)]; congr 1; rw [hx]; field_simp
  set δ : ℝ := 1 / (6 * (N : ℝ) ^ 2) - 1 / (6 * (N : ℝ) ^ 3) - 1 / (4 * (N : ℝ) ^ 4) with hδ
  have hδL : 2 + δ ≤ (2 * N + 1) * Real.log (1 + x) := by
    have : (2 * N + 1) * (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) = 2 + δ := by
      rw [hx, hδ]; field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hδ1 : 0 < 1 + δ := by
    have := StieltjesBounds.poly (by linarith : (4 : ℝ) ≤ N)
    have hp : (0 : ℝ) < ((N : ℝ) + 7 / 6) * ((N : ℝ) + 1 / 6) * ((N : ℝ) + 5 / 6) ^ 2 := by
      positivity
    by_contra hc
    replace hc := not_lt.mp hc
    have : N * (N + 1) ^ 3 * (1 + δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hP : Real.log ((N + 7 / 6) * (N + 1 / 6) * (N + 5 / 6) ^ 2) ≤
      4 * Real.log N + 3 * Real.log (1 + x) + δ := by
    calc _ ≤ Real.log (N * (N + 1) ^ 3 * (1 + δ)) :=
          Real.log_le_log (by positivity) (StieltjesBounds.poly (by linarith))
      _ = Real.log N + 3 * Real.log (N + 1) + Real.log (1 + δ) := by
          rw [Real.log_mul (by positivity) hδ1.ne', Real.log_mul hN0.ne' (by positivity),
            Real.log_pow]; push_cast; ring
      _ ≤ Real.log N + 3 * Real.log (N + 1) + δ := by
          have := Real.log_le_sub_one_of_pos hδ1; linarith
      _ = _ := by rw [hlog1]; ring
  have hexp : Real.log ((N + 7 / 6) * (N + 1 / 6) * (N + 5 / 6) ^ 2) =
      Real.log (N + 7 / 6) + Real.log (N + 1 / 6) + 2 * Real.log (N + 5 / 6) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]; push_cast; ring
  have e1 : Real.log (2 * π * (((N + 1 : ℕ) : ℝ) + 1 / 6)) =
      Real.log (2 * π) + Real.log ((N : ℝ) + 7 / 6) := by
    rw [Real.log_mul (by positivity) (by positivity)]; push_cast; ring_nf
  have e1' : Real.log (2 * π * ((N : ℝ) + 1 / 6)) =
      Real.log (2 * π) + Real.log ((N : ℝ) + 1 / 6) :=
    Real.log_mul (by positivity) (by positivity)
  have e2 : Real.log (StieltjesBounds.p (N + 1)) =
      Real.log (StieltjesBounds.p N) + Real.log ((N : ℝ) + 1 / 6) + Real.log ((N : ℝ) + 5 / 6) := by
    rw [StieltjesBounds.p_succ, Real.log_mul (StieltjesBounds.p_pos N).ne' (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  have e3 : Real.log ((N + 1).factorial : ℝ) = Real.log ((N : ℝ) + 1) + Real.log N.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]; push_cast
    ring
  simp only [StieltjesBounds.q]
  rw [e1, e1', e2, e3]
  push_cast
  rw [hlog1]
  nlinarith [hP, hexp, hδL]

/-- `(1/6)_N (5/6)_N · 2π = Γ(N+1/6) Γ(N+5/6)`. -/
theorem StieltjesBounds.p_gamma (N : ℕ) :
    StieltjesBounds.p N * (2 * π) = Real.Gamma (N + 1 / 6) * Real.Gamma (N + 5 / 6) := by
  have h1 := StieltjesBounds.gamma_ratio_real N (x := 1 / 6) (by norm_num)
  have h2 := StieltjesBounds.gamma_ratio_real N (x := 5 / 6) (by norm_num)
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 6)
  rw [show π * (1 / 6 : ℝ) = π / 6 by ring, Real.sin_pi_div_six,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at hr
  have g1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
  have g2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  simp only [StieltjesBounds.p, ← h1, ← h2]
  rw [add_comm (N : ℝ), add_comm (N : ℝ)]
  field_simp
  rw [hr]; ring

/-- `log (N + a) = log N + log (1 + a/N)` for `N ≥ 1`, `a > 0`. -/
theorem StieltjesBounds.log_add {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    Real.log (N + a) = Real.log N + Real.log (1 + a / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_mul hN0.ne' (by positivity)]; congr 1; field_simp

/-- The Binet form of `q_N`. -/
theorem StieltjesBounds.q_eq {N : ℕ} (hN : 1 ≤ N) :
    StieltjesBounds.q N = (N + 1 / 6) * Real.log (1 + (1 / 6) / N) +
      (N + 1 / 3) * Real.log (1 + (5 / 6) / N) - (N + 1 / 2) * Real.log (1 + 1 / N) +
      DLMF.Gamma.binetIntegral (N + 1 / 6) + DLMF.Gamma.binetIntegral (N + 5 / 6) -
      DLMF.Gamma.binetIntegral (N + 1) := by
  have hp : Real.log (StieltjesBounds.p N) = Real.log (Real.Gamma (N + 1 / 6)) +
      Real.log (Real.Gamma (N + 5 / 6)) - Real.log (2 * π) := by
    have h := congrArg Real.log (StieltjesBounds.p_gamma N)
    rw [Real.log_mul (StieltjesBounds.p_pos N).ne' (by positivity),
      Real.log_mul (Real.Gamma_pos_of_pos (by positivity)).ne'
        (Real.Gamma_pos_of_pos (by positivity)).ne'] at h
    linarith
  have hf : Real.log (N.factorial : ℝ) = Real.log (Real.Gamma (N + 1)) := by
    rw [Real.Gamma_nat_eq_factorial]
  have b1 := DLMF.Gamma.log_Gamma_eq_add_binetIntegral (x := (N : ℝ) + 1 / 6) (by positivity)
  have b2 := DLMF.Gamma.log_Gamma_eq_add_binetIntegral (x := (N : ℝ) + 5 / 6) (by positivity)
  have b3 := DLMF.Gamma.log_Gamma_eq_add_binetIntegral (x := (N : ℝ) + 1) (by positivity)
  have l1 := StieltjesBounds.log_add hN (a := 1 / 6) (by norm_num)
  have l2 := StieltjesBounds.log_add hN (a := 5 / 6) (by norm_num)
  have l3 := StieltjesBounds.log_add hN (a := 1) (by norm_num)
  have e1 : Real.log (2 * π * ((N : ℝ) + 1 / 6)) =
      Real.log (2 * π) + Real.log ((N : ℝ) + 1 / 6) :=
    Real.log_mul (by positivity) (by positivity)
  have e2 : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) (by positivity)
  simp only [StieltjesBounds.q]
  rw [hp, hf, b1, b2, b3, e1, l1, l2, l3, e2]
  ring

/-- `q_N → 0` as `N → ∞` (Stirling). -/
theorem StieltjesBounds.tendsto_q : Tendsto StieltjesBounds.q atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : ∀ t : ℝ, Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 + t / N)) atTop (𝓝 t) :=
    fun t => (Real.tendsto_mul_log_one_add_div_atTop t).comp hn
  have hB : ∀ t : ℝ, Tendsto (fun N : ℕ => Real.log (1 + t / N)) atTop (𝓝 0) := by
    intro t
    have h : Tendsto (fun N : ℕ => 1 + t / (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn)
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp h
    simpa [Function.comp_def] using this
  have hC : ∀ a : ℝ, 0 < a →
      Tendsto (fun N : ℕ => DLMF.Gamma.binetIntegral (N + a)) atTop (𝓝 0) := by
    intro a ha
    have hu : Tendsto (fun N : ℕ => 1 / (12 * ((N : ℝ) + a))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_right _ a hn))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun N => ?_) (fun N => ?_)
    · exact (DLMF.Gamma.binetIntegral_mem (by positivity)).1
    · exact (DLMF.Gamma.binetIntegral_mem (by positivity)).2
  have hD : ∀ a t : ℝ, Tendsto (fun N : ℕ => ((N : ℝ) + a) * Real.log (1 + t / N)) atTop (𝓝 t) := by
    intro a t
    have := (hA t).add ((hB t).const_mul a)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun N => ?_
    ring
  have hall := ((((hD (1 / 6) (1 / 6)).add (hD (1 / 3) (5 / 6))).sub (hD (1 / 2) 1)).add
    (hC (1 / 6) (by norm_num))).add (hC (5 / 6) (by norm_num)) |>.sub (hC 1 one_pos)
  rw [show (1 / 6 + 5 / 6 - 1 + 0 + 0 - 0 : ℝ) = 0 by norm_num] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [StieltjesBounds.q_eq hN]

/-- `q_N ≥ 0` for `N ≥ 6`. -/
theorem StieltjesBounds.q_nonneg {N : ℕ} (hN : 6 ≤ N) : 0 ≤ StieltjesBounds.q N := by
  have hmono : ∀ n, N ≤ n → StieltjesBounds.q n ≤ StieltjesBounds.q N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (StieltjesBounds.q_succ_le (hN.trans hn)).trans ih
  exact le_of_tendsto StieltjesBounds.tendsto_q (eventually_atTop.mpr ⟨N, hmono⟩)

/-- `u_N = p_N/(2^N N!)`. -/
theorem StieltjesBounds.airyU_eq (N : ℕ) : airyU N = StieltjesBounds.p N /
    (2 ^ N * N.factorial) := rfl

/-- `u_N > 0`. -/
theorem StieltjesBounds.airyU_pos (N : ℕ) : 0 < airyU N := by
  rw [StieltjesBounds.airyU_eq]; have := StieltjesBounds.p_pos N; positivity

/-- `(N/(2e))^N ≤ √(2π(N + 1/6)) u_N` for `N ≤ 5`. -/
theorem StieltjesBounds.gamma_inequality_small {N : ℕ} (hN : N ≤ 5) :
    ((N : ℝ) / (2 * Real.exp 1)) ^ N ≤ Real.sqrt (2 * π * (N + 1 / 6)) * airyU N := by
  have he := Real.exp_one_gt_d9
  have hπ := Real.pi_gt_d6
  have hu := StieltjesBounds.airyU_pos N
  have h1 : ((N : ℝ) / (2 * Real.exp 1)) ^ N ≤ ((N : ℝ) / (2 * 2.7182818283)) ^ N :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) N
  have h2 : Real.sqrt (2 * 3.141592 * (N + 1 / 6)) * airyU N ≤
      Real.sqrt (2 * π * (N + 1 / 6)) * airyU N :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by gcongr)) hu.le
  refine h1.trans (le_trans ?_ h2)
  rw [← Real.sqrt_sq hu.le, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  interval_cases N <;> norm_num [airyU, ascPochhammer_succ_eval, Nat.factorial]

/-- `(N/(2e))^N ≤ √(2π(N + 1/6)) u_N` for `N ≥ 6`. -/
theorem StieltjesBounds.gamma_inequality_large {N : ℕ} (hN : 6 ≤ N) :
    ((N : ℝ) / (2 * Real.exp 1)) ^ N ≤ Real.sqrt (2 * π * (N + 1 / 6)) * airyU N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq := StieltjesBounds.q_nonneg hN
  have hp := StieltjesBounds.p_pos N
  rw [← Real.log_le_log_iff (by positivity) (by have := StieltjesBounds.airyU_pos N; positivity),
    Real.log_pow, Real.log_div hN0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (StieltjesBounds.airyU_pos N).ne',
    Real.log_sqrt (by positivity), StieltjesBounds.airyU_eq, Real.log_div hp.ne' (by positivity),
    Real.log_mul (x := (2 : ℝ) ^ N) (by positivity) (by positivity), Real.log_pow]
  have e1 : Real.log (2 * π * ((N : ℝ) + 1 / 6)) =
      Real.log (2 * π) + Real.log ((N : ℝ) + 1 / 6) :=
    Real.log_mul (by positivity) (by positivity)
  simp only [StieltjesBounds.q] at hq
  linarith

/-- **The sharp Gamma inequality** `(N/(2e))^N ≤ √(2π(N+1/6)) u_N` behind the last sector of
DLMF 9.7.17 (`max_Y Y^N e^{-2Y} = (N/(2e))^N`). -/
theorem StieltjesBounds.gamma_inequality (N : ℕ) :
    ((N : ℝ) / (2 * Real.exp 1)) ^ N ≤ Real.sqrt (2 * π * (N + 1 / 6)) * airyU N := by
  rcases le_or_gt N 5 with h | h
  · exact StieltjesBounds.gamma_inequality_small h
  · exact StieltjesBounds.gamma_inequality_large h

end DLMF.Airy
end
