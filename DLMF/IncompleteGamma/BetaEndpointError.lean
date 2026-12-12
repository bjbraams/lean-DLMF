/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaEndpointData
import DLMF.IncompleteGamma.BetaEndpointBounds
import DLMF.Gamma.Asymptotics.Stirling
import Mathlib.Analysis.Calculus.Taylor

/-!
# Exact endpoint bounds in the fixed-second-parameter beta expansion

The endpoint moments have the precise Pochhammer bound
`‖F_N(a,b,ξ)‖ ≤ ‖(b)_N‖ a^(-(b+N))` for `a,b > 0` and `ξ ≥ 0`.
A bound `‖f^(N)(u)‖ ≤ M N!` for the generating kernel gives the finite endpoint
error with exactly the constant `M`. The absolute error is `O(a⁻ᴺ)` uniformly
for the full closed beta argument interval `[0,1]`.

Temme, *Special Functions* (1996), Chapter 11, equations (11.43)–(11.44),
pages 291–292. The approximation is assigned its exact limiting value zero at
`x=0`, so the uniform error includes both endpoints. These estimates support the
endpoint expansion of DLMF 8.18.3–8.18.6.

The proofs use Mathlib's Gamma moment integral, the Lagrange Taylor remainder,
and the proved normalized Beta Laplace integral. The Gamma ratio limit controls
the prefactor uniformly at large positive parameters.

## Main results

* `norm_betaEndpointAuxiliaryF_le_pochhammer`: the exact auxiliary moment bound.
* `Real.abs_betaGeneratingKernel_sub_sum_le`: the normalized Taylor bound.
* `norm_regularizedIncompleteBeta_sub_endpointApproximation_le`: the finite error.
* `exists_betaEndpointApproximation_uniform_remainder`: uniform closed-interval error.
-/

public noncomputable section

open Complex Filter Set Finset MeasureTheory
open DLMF.Confluent.IncompleteBetaUniform
open scoped Real Topology

namespace DLMF.Statistical

/-- The actual finite endpoint expansion, with the limiting value at zero.
Temme (11.43)–(11.44). -/
@[expose]
def betaEndpointApproximation (a b : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else Gamma (a + b) / Gamma a *
    ∑ n ∈ range N, Real.betaGeneratingCoeff b (Real.betaXi x) n *
      betaEndpointAuxiliaryF n a b (Real.betaXi x)

/-- The defining finite approximation, including the endpoint convention. -/
theorem betaEndpointApproximation_def (a b : ℝ) (N : ℕ) (x : ℝ) :
    betaEndpointApproximation a b N x =
      if x = 0 then 0 else Gamma (a + b) / Gamma a *
        ∑ n ∈ range N, Real.betaGeneratingCoeff b (Real.betaXi x) n *
          betaEndpointAuxiliaryF n a b (Real.betaXi x) := rfl

/-- The endpoint approximation is exactly zero at the zero beta argument. -/
@[simp] theorem betaEndpointApproximation_zero (a b : ℝ) (N : ℕ) :
    betaEndpointApproximation a b N 0 = 0 := by
  simp [betaEndpointApproximation]

/-- The exact source moment bound, with the full rising-factorial constant.
Temme (11.43)–(11.44). -/
theorem norm_betaEndpointAuxiliaryF_le_pochhammer {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hξ : 0 ≤ ξ) (N : ℕ) :
    ‖betaEndpointAuxiliaryF N a b ξ‖ ≤
      ‖DLMF.Hypergeometric.pochhammer b N‖ * a ^ (-(b + N)) := by
  let f : ℝ → ℝ := fun t => (t - ξ) ^ N * t ^ (b - 1) * Real.exp (-a * t)
  let g : ℝ → ℝ := fun t => t ^ N * t ^ (b - 1) * Real.exp (-a * t)
  have hf : IntegrableOn f (Ioi ξ) := integrableOn_betaEndpointAuxiliary_integrand N ha hb hξ
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [sub_zero] using integrableOn_betaEndpointAuxiliary_integrand N ha hb (le_refl (0 :
        ℝ))
  have hf0 : 0 ≤ ∫ t in Ioi ξ, f t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    dsimp only [f]
    have ht0 : 0 ≤ t := hξ.trans ht.le
    have htξ : 0 ≤ t - ξ := sub_nonneg.mpr ht.le
    positivity
  have hnorm : ‖betaEndpointAuxiliaryF N a b ξ‖ = (∫ t in Ioi ξ, f t) / Real.Gamma b := by
    rw [betaEndpointAuxiliaryF, norm_div, Complex.Gamma_ofReal, Complex.norm_real,
        Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0,
      abs_of_pos (Real.Gamma_pos_of_pos hb)]
  have hle : (∫ t in Ioi ξ, f t) ≤ ∫ t in Ioi 0, g t := by
    calc
      _ ≤ ∫ t in Ioi ξ, g t := by
        apply setIntegral_mono_on hf (hg.mono_set (Ioi_subset_Ioi hξ)) measurableSet_Ioi
        intro t ht
        have ht0 : 0 ≤ t := hξ.trans ht.le
        have htξ : 0 ≤ t - ξ := sub_nonneg.mpr (mem_Ioi.mp ht).le
        dsimp only [f, g]
        gcongr
        linarith
      _ ≤ _ := by
        apply setIntegral_mono_set hg
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          dsimp only [g]
          have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
          positivity
        · exact ae_of_all _ fun t ht => hξ.trans_lt ht
  have hval : (∫ t in Ioi 0, g t) = a ^ (-(b + N)) * Real.Gamma (b + N) := by
    calc
      _ = ∫ t in Ioi 0, t ^ (b + N - 1) * Real.exp (-(a * t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [g]
        rw [← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 2 <;> ring
      _ = _ := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) ha, one_div,
          Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  have hγ : Real.Gamma (b + N) =
      ‖DLMF.Hypergeometric.pochhammer b N‖ * Real.Gamma b := by
    have h := congrArg norm (DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma
      (α := (b : ℂ)) (by simpa using hb) N)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hb),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < b + N))] using h
  rw [hnorm]
  calc
    _ ≤ (∫ t in Ioi 0, g t) / Real.Gamma b :=
      div_le_div_of_nonneg_right hle (Real.Gamma_pos_of_pos hb).le
    _ = _ := by rw [hval, hγ]; field_simp

/-- A global normalized derivative bound gives the exact factorial Taylor error
for the endpoint generating kernel on any nonnegative interval. -/
theorem Real.abs_betaGeneratingKernel_sub_sum_le {b ξ t M : ℝ} {N : ℕ} (hξ : 0 ≤ ξ) (hξt : ξ ≤ t)
    (hN : 1 ≤ N)
    (hderiv : ∀ u : ℝ, 0 ≤ u →
      ‖iteratedDeriv N (Real.betaGeneratingKernel b) u‖ ≤ M * N.factorial) :
    |Real.betaGeneratingKernel b t - ∑ k ∈ range N,
      Real.betaGeneratingCoeff b ξ k * (t - ξ) ^ k| ≤ M * (t - ξ) ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  by_cases he : ξ = t
  · subst t
    simp [sum_range_succ', Real.betaGeneratingCoeff]
  have hcd : ContDiff ℝ (n + 1) (Real.betaGeneratingKernel b) :=
    contDiff_iff_contDiffAt.mpr fun u => (analyticAt_betaGeneratingKernel b u).contDiffAt
  obtain ⟨u, hu, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he hcd.contDiffOn
  have hp : taylorWithinEval (Real.betaGeneratingKernel b) n (uIcc ξ t) ξ t =
      ∑ k ∈ range (n + 1), Real.betaGeneratingCoeff b ξ k * (t - ξ) ^ k := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (analyticAt_betaGeneratingKernel b ξ).contDiffAt (left_mem_uIcc)]
    simp only [Real.betaGeneratingCoeff, smul_eq_mul]
    ring
  rw [hp] at hrem
  have hu0 : 0 ≤ u := hξ.trans (by simpa only [min_eq_left hξt] using hu.1.le)
  have hd := hderiv u hu0
  rw [Real.norm_eq_abs] at hd
  rw [hrem, abs_div, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hξt),
    Nat.abs_cast]
  calc
    _ ≤ (M * (n + 1).factorial) * (t - ξ) ^ (n + 1) / (n + 1).factorial := by gcongr
    _ = _ := by field_simp

-- `_hM` is a hypothesis of the source statement; the proof does not use it.
/-- Every bound on the normalized `N`th derivative gives the precise finite beta error.
Taking the supremum of that derivative gives the source constant `M_N`, whose finiteness
is the existing bounded-derivative theorem for positive orders.
Temme (11.43)–(11.44). -/
theorem norm_regularizedIncompleteBeta_sub_endpointApproximation_le
    {a b x M : ℝ} {N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x ≤ 1) (hN : 1 ≤ N) (_hM : 0 ≤ M)
    (hderiv : ∀ u : ℝ, 0 ≤ u →
      ‖iteratedDeriv N (Real.betaGeneratingKernel b) u‖ ≤ M * N.factorial) :
    ‖regularizedIncompleteBeta a b x - betaEndpointApproximation a b N x‖ ≤
      _root_.Real.Gamma (a + b) / _root_.Real.Gamma a * M *
        ‖betaEndpointAuxiliaryF N a b (Real.betaXi x)‖ := by
  have hξ : 0 ≤ Real.betaXi x := neg_nonneg.mpr (Real.log_nonpos hx.le hx1)
  have hTaylor := fun (t : ℝ) (ht : Real.betaXi x ≤ t) =>
    Real.abs_betaGeneratingKernel_sub_sum_le (t := t) hξ ht hN hderiv
  have h := norm_integral_generatingKernel_sub_sum_le ha hb hξ hTaylor
  have hnorm : ‖Gamma ((a : ℂ) + b) / Gamma a‖ = Real.Gamma (a + b) / Real.Gamma a := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (add_pos ha hb)),
      abs_of_pos (Real.Gamma_pos_of_pos ha)]
  have hga : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hgab : Gamma ((a : ℂ) + b) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using add_pos ha hb)
  have he : regularizedIncompleteBeta a b x - betaEndpointApproximation a b N x =
      (Gamma ((a : ℂ) + b) / Gamma a) *
        ((((∫ t : ℝ in Ioi (Real.betaXi x),
          t ^ (b - 1) * Real.exp (-a * t) * Real.betaGeneratingKernel b t : ℝ) : ℂ) /
          Gamma b) - ∑ k ∈ range N, Real.betaGeneratingCoeff b (Real.betaXi x) k *
            betaEndpointAuxiliaryF k a b (Real.betaXi x)) := by
    rw [← normalizedIncompleteBeta_eq_laplace_integral ha hb hx hx1,
      betaEndpointApproximation_def, ite_eq_right hx.ne']
    field_simp [hga, hgab]
  rw [he, norm_mul]
  calc
    _ ≤ ‖Gamma ((a : ℂ) + b) / Gamma a‖ *
        (M * ‖betaEndpointAuxiliaryF N a b (Real.betaXi x)‖) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [hnorm]; ring

/-- The absolute beta error is `O(a⁻ᴺ)` uniformly on the entire closed argument interval.
Temme (11.43)–(11.44). -/
theorem exists_betaEndpointApproximation_uniform_remainder {b : ℝ} (hb : 0 < b)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ a x : ℝ, R ≤ a → 0 ≤ x → x ≤ 1 →
      ‖regularizedIncompleteBeta a b x - betaEndpointApproximation a b N x‖ ≤
        C * a ^ (-(N : ℝ)) := by
  obtain ⟨M, hM, hderiv⟩ := exists_norm_iteratedDeriv_betaGeneratingKernel_le hb hN
  have hratio := DLMF.Gamma.tendsto_Gamma_add_div_Gamma_mul_cpow (b : ℂ)
  have hsmall : ∀ᶠ a : ℝ in atTop,
      ‖Gamma ((a : ℂ) + b) / (Gamma a * (a : ℂ) ^ (b : ℂ))‖ < 2 :=
    hratio.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hsmall
  let P : ℝ := ‖DLMF.Hypergeometric.pochhammer b N‖
  refine ⟨2 * (M + 1) * P + 1, max R 1, by positivity, by positivity, ?_⟩
  intro a x ha hx hx1
  have ha1 : 1 ≤ a := (le_max_right R 1).trans ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hα : ‖Gamma ((a : ℂ) + b) / (Gamma a * (a : ℂ) ^ (b : ℂ))‖ =
      Real.Gamma (a + b) / (Real.Gamma a * a ^ b) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow ha0.le, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr := (hR a ((le_max_left R 1).trans ha)).le
  rw [hα] at hr
  have hgam : Real.Gamma (a + b) / Real.Gamma a ≤ 2 * a ^ b := by
    calc
      _ = (Real.Gamma (a + b) / (Real.Gamma a * a ^ b)) * a ^ b := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (Real.rpow_pos_of_pos ha0 b).le
  by_cases hx0 : x = 0
  · subst x
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    simp only [betaEndpointApproximation_zero, sub_zero, regularizedIncompleteBeta,
      Complex.ofReal_zero, zero_ne_one, ↓reduceIte, Complex.zero_cpow haC,
      mul_zero, zero_mul, norm_zero]
    positivity
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hD : ∀ u : ℝ, 0 ≤ u →
      ‖iteratedDeriv N (Real.betaGeneratingKernel b) u‖ ≤ (M + 1) * N.factorial := by
    intro u hu
    apply (hderiv u hu).trans
    have hfac : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast (Nat.factorial_pos N)
    nlinarith
  have he := norm_regularizedIncompleteBeta_sub_endpointApproximation_le
    ha0 hb hxpos hx1 hN (by positivity : 0 ≤ M + 1) hD
  have hf := norm_betaEndpointAuxiliaryF_le_pochhammer ha0 hb
    (neg_nonneg.mpr (Real.log_nonpos hxpos.le hx1) : 0 ≤ Real.betaXi x) N
  have hpow : a ^ b * a ^ (-(b + N)) = a ^ (-(N : ℝ)) := by
    rw [← Real.rpow_add ha0]
    congr 1
    ring
  calc
    _ ≤ Real.Gamma (a + b) / Real.Gamma a * (M + 1) *
        (P * a ^ (-(b + N))) := by
      apply he.trans
      apply mul_le_mul_of_nonneg_left hf
      positivity
    _ ≤ (2 * a ^ b) * (M + 1) * (P * a ^ (-(b + N))) := by gcongr
    _ = (2 * (M + 1) * P) * a ^ (-(N : ℝ)) := by
      calc
        _ = (2 * (M + 1) * P) * (a ^ b * a ^ (-(b + N))) := by ring
        _ = _ := by rw [hpow]
    _ ≤ _ := by gcongr; linarith

end DLMF.Statistical
