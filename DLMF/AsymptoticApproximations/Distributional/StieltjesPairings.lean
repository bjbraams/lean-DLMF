/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import DLMF.AsymptoticApproximations.Distributional.StieltjesRemainderMellin
import DLMF.AsymptoticApproximations.Distributional.StieltjesKernels
import DLMF.AsymptoticApproximations.Distributional.StieltjesTail
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Distributional Stieltjes expansions

The distributional pairings with Schwartz test functions in DLMF 2.6.17 and 2.6.20.
-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology Nat

namespace DLMF.AsymptoticApproximations

open Complex

/-- The subtracted Taylor polynomial in the integral representation of a remainder pairing. -/
private def stieltjesTaylorSubtraction (u : SchwartzMap ℝ ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  u t - ∑ j ∈ range n, (t : ℂ) ^ j * iteratedDeriv j u 0 / (j ! : ℂ)

/-- Separate the next Taylor term in the Stieltjes subtraction. -/
private lemma stieltjesTaylorSubtraction_succ (u : SchwartzMap ℝ ℂ) (n : ℕ) (t : ℝ) :
    stieltjesTaylorSubtraction u n t = stieltjesTaylorSubtraction u (n + 1) t +
      (t : ℂ) ^ n * iteratedDeriv n u 0 / (n ! : ℂ) := by
  simp only [stieltjesTaylorSubtraction, sum_range_succ]
  ring

/-- The Schwartz test derivatives are bounded by `C/(1+t)²` on the positive ray. -/
private lemma exists_norm_iteratedDeriv_le_div_one_add_sq (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ‖iteratedDeriv n u t‖ ≤ C / (1 + t) ^ 2 := by
  obtain ⟨A, hA, hAt⟩ := u.decay 0 n
  obtain ⟨B, hB, hBt⟩ := u.decay 2 n
  refine ⟨2 * (A + B), by positivity, fun t ht => ?_⟩
  have ha : ‖iteratedDeriv n u t‖ ≤ A := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hAt t
  have hb : t ^ 2 * ‖iteratedDeriv n u t‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg ht.le] using hBt t
  rw [le_div_iff₀ (by positivity)]
  calc
    ‖iteratedDeriv n u t‖ * (1 + t) ^ 2 ≤ ‖iteratedDeriv n u t‖ * (2 * (1 + t ^ 2)) := by
      gcongr
      nlinarith [sq_nonneg (t - 1)]
    _ = 2 * (‖iteratedDeriv n u t‖ + t ^ 2 * ‖iteratedDeriv n u t‖) := by ring
    _ ≤ _ := by gcongr

/-- Taylor's integral remainder on the positive ray. -/
private lemma stieltjesTaylorSubtraction_succ_eq_integral (u : SchwartzMap ℝ ℂ)
    (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    stieltjesTaylorSubtraction u (N + 1) τ =
      (N ! : ℂ)⁻¹ *
        ∫ t in Ioc 0 τ, (((τ - t) ^ N : ℝ) : ℂ) * iteratedDeriv (N + 1) u t := by
  have hd : UniqueDiffOn ℝ (uIcc 0 τ) := uniqueDiffOn_uIcc hτ.ne
  have he (k : ℕ) (t : ℝ) (ht : t ∈ uIcc 0 τ) :
      iteratedDerivWithin k u (uIcc 0 τ) t = iteratedDeriv k u t :=
    iteratedDerivWithin_eq_iteratedDeriv hd (u.smooth _).contDiffAt ht
  have hpol : taylorWithinEval u N (uIcc 0 τ) 0 τ =
      ∑ j ∈ range (N + 1), (τ : ℂ) ^ j * iteratedDeriv j u 0 / (j ! : ℂ) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro j _
    rw [he j 0 left_mem_uIcc, sub_zero, real_smul, ofReal_mul, ofReal_inv, ofReal_pow,
      ofReal_natCast]
    ring
  have h := taylor_integral_remainder (f := (u : ℝ → ℂ)) (x₀ := 0) (x := τ) (n := N)
    (u.smooth _).contDiffOn
  rw [hpol, intervalIntegral.integral_of_le hτ.le] at h
  rw [stieltjesTaylorSubtraction, h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht' : t ∈ uIcc 0 τ := by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self ht
  rw [he (N + 1) t ht', real_smul, ofReal_div, ofReal_natCast]
  ring

/-- Fubini and Taylor's formula identify the repeated-tail pairing with Taylor subtraction. -/
private lemma remainderPairing_eq_integral_taylorSubtraction {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖f τ‖ / (1 + τ)) (Ioi 0))
    (u : SchwartzMap ℝ ℂ) :
    remainderPairing (N + 1) f u =
      (∫ τ in Ioi (0 : ℝ), f τ * stieltjesTaylorSubtraction u (N + 1) τ) ∧
    IntegrableOn (fun τ => f τ * stieltjesTaylorSubtraction u (N + 1) τ) (Ioi 0) := by
  let g := hf.mk f
  have hfg : f =ᵐ[volume.restrict (Ioi 0)] g := hf.ae_eq_mk
  have hg := hf.stronglyMeasurable_mk
  have hPg : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0) := by
    refine hP.congr_fun_ae ?_
    filter_upwards [hfg] with τ hτ
    rw [hτ]
  have htail (t : ℝ) (ht : 0 ≤ t) :
      repeatedTailIntegral (N + 1) f t = repeatedTailIntegral (N + 1) g t := by
    rw [repeatedTailIntegral_def, repeatedTailIntegral_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht) hfg] with τ hτ
    rw [hτ]
  have hremainder : remainderPairing (N + 1) f u = remainderPairing (N + 1) g u := by
    rw [remainderPairing_def, remainderPairing_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [htail t ht.le]
  have htest : Continuous (iteratedDeriv (N + 1) u) :=
    (u.smooth (N + 1 : ℕ)).continuous_iteratedDeriv (N + 1) le_rfl
  obtain ⟨C, _, hC⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u (N + 1)
  have hswap := integral_tailIntegral_mul_eq_swap hg htest.stronglyMeasurable hPg hC
  have hsgn : (-1 : ℂ) ^ (N + 1) * ((-1 : ℂ) ^ (N + 1) / (N ! : ℂ)) = (N ! : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_pow]
    simp
  have heq : EqOn
      (fun τ => (N ! : ℂ)⁻¹ *
        (g τ * ∫ t in Ioc 0 τ, (((τ - t) ^ N : ℝ) : ℂ) * iteratedDeriv (N + 1) u t))
      (fun τ => g τ * stieltjesTaylorSubtraction u (N + 1) τ) (Ioi 0) := by
    intro τ (hτ : 0 < τ)
    dsimp only
    rw [stieltjesTaylorSubtraction_succ_eq_integral u N hτ]
    ring
  have ha : (fun τ => g τ * stieltjesTaylorSubtraction u (N + 1) τ) =ᵐ[volume.restrict (Ioi 0)]
      (fun τ => f τ * stieltjesTaylorSubtraction u (N + 1) τ) := by
    filter_upwards [hfg] with τ hτ
    rw [hτ]
  have hi := IntegrableOn.congr_fun (hswap.2.const_mul ((N ! : ℂ)⁻¹)) heq measurableSet_Ioi
  refine ⟨?_, hi.congr ha⟩
  rw [hremainder, remainderPairing_def]
  simp only [repeatedTailIntegral_def, Nat.add_sub_cancel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc, hsgn, hswap.1, ← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioi heq).trans (integral_congr_ae ha)

/-- The Beta integral for the repeated tail of a power. -/
private lemma integral_tail_stieltjesPower {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (N : ℕ) :
    (∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * ((τ ^ (-((N : ℝ) + 1 + α)) : ℝ) : ℂ)) =
      ((t ^ (-α) : ℝ) : ℂ) * ((N ! : ℂ) / (((ascPochhammer ℝ (N + 1)).eval α : ℝ) : ℂ)) := by
  let F : ℝ → ℝ := fun y => t / y
  let G : ℝ → ℂ := fun τ => (((τ - t) ^ N : ℝ) : ℂ) * ((τ ^ (-((N : ℝ) + 1 + α)) : ℝ) : ℂ)
  have hderiv (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt F (-t / y ^ 2) (Ioo 0 1) y := by
    have h := (hasDerivAt_const y t).div (hasDerivAt_id y) hy.1.ne'
    simpa [F, Pi.div_def, id] using h.hasDerivWithinAt
  have hinj : InjOn F (Ioo 0 1) := by
    intro x hx y hy he
    dsimp only [F] at he
    field_simp [ne_of_gt hx.1, ne_of_gt hy.1] at he
    nlinarith
  have himage : F '' (Ioo 0 1) = Ioi t := by
    ext τ
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [F, Set.mem_Ioi]
      exact (lt_div_iff₀ hy.1).2 (by nlinarith [hy.2])
    · intro hτ
      have hτ' : t < τ := hτ
      have hτ₀ := ht.trans hτ'
      exact ⟨t / τ, ⟨div_pos ht hτ₀, (div_lt_one hτ₀).2 hτ'⟩, by
        dsimp [F]
        field_simp⟩
  -- fold the integrand into the local name `G`
  change (∫ τ in Ioi t, G τ) = _
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcalc : EqOn (fun y : ℝ => |(-t / y ^ 2)| • G (F y))
      (fun y : ℝ => ((t ^ (-α) : ℝ) : ℂ) * (y : ℂ) ^ ((α : ℂ) - 1) *
        (1 - (y : ℂ)) ^ N) (Ioo 0 1) := by
    intro y (hy : y ∈ Ioo (0 : ℝ) 1)
    have hty : 0 < t / y := div_pos ht hy.1
    have hdiff : t / y - t = (t / y) * (1 - y) := by
      field_simp [hy.1.ne']
    have hrest : (t / y) ^ ((N : ℝ) + 1) * (t / y) ^ (-((N : ℝ) + 1 + α)) =
        (t / y) ^ (-α) := by
      rw [← Real.rpow_add hty]
      congr 1
      ring
    have hreal :
        |(-t / y ^ 2)| * ((t / y - t) ^ N * (t / y) ^ (-((N : ℝ) + 1 + α))) =
          t ^ (-α) * y ^ (α - 1) * (1 - y) ^ N := by
      rw [abs_div, abs_neg, abs_of_pos ht, abs_of_nonneg (sq_nonneg y), hdiff, mul_pow]
      calc
        _ = (1 - y) ^ N *
            ((t / y) ^ ((N : ℝ) + 1) * (t / y) ^ (-((N : ℝ) + 1 + α))) / y := by
          rw [Real.rpow_add hty, Real.rpow_natCast, Real.rpow_one]
          ring
        _ = _ := by
          rw [hrest, Real.div_rpow ht.le hy.1.le, Real.rpow_sub hy.1, Real.rpow_one,
            Real.rpow_neg hy.1.le]
          field_simp
    simp only [G, F, real_smul, ← ofReal_mul, ← ofReal_sub, ← ofReal_one,
      ← ofReal_pow, ← ofReal_cpow hy.1.le]
    exact congrArg Complex.ofReal hreal
  rw [setIntegral_congr_fun measurableSet_Ioo hcalc]
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hb : (∫ y : ℝ in (0 : ℝ)..1, (y : ℂ) ^ ((α : ℂ) - 1) * (1 - (y : ℂ)) ^ N) =
      betaIntegral (α : ℂ) ((N : ℂ) + 1) := by
    simp only [betaIntegral, add_sub_cancel_right, cpow_natCast]
  rw [hb, betaIntegral_eval_nat_add_one_right (by simpa only [ofReal_re] using hα)]
  congr 2
  have hp (n : ℕ) :
      ∏ j ∈ range n, ((α : ℂ) + j) = (((ascPochhammer ℝ n).eval α : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, ascPochhammer_succ_eval, ofReal_mul, ofReal_add, ofReal_natCast]
  exact hp _

/-- Pairing a power distribution is ordinary integration after Taylor subtraction. -/
private lemma powPairing_eq_integral_taylorSubtraction {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (n : ℕ) (u : SchwartzMap ℝ ℂ) :
    powPairing α n u =
      (∫ t in Ioi (0 : ℝ), ((t ^ (-((n : ℝ) + α)) : ℝ) : ℂ) *
        stieltjesTaylorSubtraction u n t) ∧
    IntegrableOn (fun t => ((t ^ (-((n : ℝ) + α)) : ℝ) : ℂ) *
      stieltjesTaylorSubtraction u n t) (Ioi 0) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, stieltjesTaylorSubtraction, range_zero, sum_empty, sub_zero]
    refine ⟨by simp [powPairing_def], ?_⟩
    obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u 0
    simp only [iteratedDeriv_zero] at hC
    refine ((integrableOn_rpow_neg_div_one_add hα hα1).const_mul C).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
    · have hcont : Continuous (u : ℝ → ℂ) := (u.smooth 0).continuous
      exact ((by fun_prop : Measurable fun t : ℝ =>
        ((t ^ (-α) : ℝ) : ℂ)).mul hcont.measurable).aestronglyMeasurable
    · have hpow : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
      rw [norm_mul, norm_real, Real.norm_of_nonneg hpow]
      have hden : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      calc
        t ^ (-α) * ‖u t‖ ≤ t ^ (-α) * (C / (1 + t) ^ 2) :=
          mul_le_mul_of_nonneg_left (hC t ht) hpow
        _ ≤ t ^ (-α) * (C / (1 + t)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC₀.le (by positivity) hden) hpow
        _ = _ := by ring
  | succ N =>
    let g : ℝ → ℂ := fun τ => ((τ ^ (-((N : ℝ) + 1 + α)) : ℝ) : ℂ)
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
      (by dsimp [g]; fun_prop : Measurable g).aestronglyMeasurable
    have hg : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0) := by
      refine (integrableOn_rpow_neg_div_one_add hα hα1).congr_fun ?_ measurableSet_Ioi
      intro τ (hτ : 0 < τ)
      simp only [g, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
      rw [← Real.rpow_natCast, ← Real.rpow_add hτ]
      congr 2
      push_cast
      ring
    rw [Nat.cast_succ]
    have hpair := remainderPairing_eq_integral_taylorSubtraction hmeas hg u
    refine ⟨?_, hpair.2⟩
    -- restate the goal in the form of `hpair.1`
    change powPairing α (N + 1) u = ∫ t in Ioi (0 : ℝ), g t *
      stieltjesTaylorSubtraction u (N + 1) t
    rw [← hpair.1]
    rw [powPairing_def, remainderPairing_def, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hβ := integral_tail_stieltjesPower hα ht N
    simp only [repeatedTailIntegral_def, Nat.add_sub_cancel]
    have hβ' : (∫ τ in Ioi t, ((τ - t) ^ N : ℝ) * g τ) =
        ((t ^ (-α) : ℝ) : ℂ) * ((N ! : ℂ) /
          (((ascPochhammer ℝ (N + 1)).eval α : ℝ) : ℂ)) := by
      exact hβ
    rw [hβ']
    have hN : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hsgn : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by rw [← mul_pow]; simp
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) *
          ((N ! : ℂ)⁻¹ * (N ! : ℂ)) *
          ((((ascPochhammer ℝ (N + 1)).eval α : ℝ) : ℂ)⁻¹ *
            ((t ^ (-α) : ℝ) : ℂ) * iteratedDeriv (N + 1) u t) := by
              rw [hsgn, inv_mul_cancel₀ hN]
              simp [mul_assoc]
      _ = _ := by ring

/-- Mellin transform of the Stieltjes remainder below real part one. -/
private lemma hasMellin_stieltjesRemainder_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    (j : ℕ) : HasMellin (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1) (M ((j : ℂ) + 1)) := by
  obtain ⟨σ, _, hσα, hStrip⟩ := hM.2
  let c : ℝ := (σ + α) / 2
  have hc : σ < c := by dsimp [c]; linarith
  have hcα : c < α := by dsimp [c]; linarith
  have hconv : MellinConvergent (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1) :=
    mellinConvergent_stieltjesRemainder_of_between hf
      (hStrip (c : ℂ) (by simpa using hc) (by simpa using hcα)).1
      (by simp; linarith [show 0 ≤ (j : ℝ) by positivity])
      (by simp; linarith) (by simp; linarith [hf.alpha_pos])
  exact ⟨hconv, (mellin_eq_stieltjesRemainder_of_lt_one hf hα hM j hconv).symm⟩

/-- DLMF 2.6.17 (with 2.6.18 and 2.6.19): for `0 < α < 1` and `n ≥ 1`, the distribution
associated with `f` decomposes as
`⟨f, φ⟩ = ∑_{s<n} a_s ⟨t^{-s-α}, φ⟩ - ∑_{s=1}^{n} c_s ⟨δ^{(s-1)}, φ⟩ + ⟨f_n, φ⟩`
for every Schwartz function `φ`, with `c_s = (-1)^s 𝓜f(s)/(s-1)!`. In the language of
distributions this is DLMF 2.6.41. -/
@[dlmf 2.6.E17, dlmf 2.6.E41]
theorem functionPairing_eq_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    {n : ℕ} (hn : 1 ≤ n) (u : SchwartzMap ℝ ℂ) :
    functionPairing f u =
      ∑ s ∈ range n, a s * powPairing α s u -
        ∑ s ∈ Icc 1 n, stieltjesDeltaCoeff M s * diracDerivPairing (s - 1) u +
        remainderPairing n (stieltjesRemainder f α a n) u := by
  let r (n : ℕ) := stieltjesRemainder f α a n
  let S (n : ℕ) := ∫ t in Ioi (0 : ℝ), r n t * stieltjesTaylorSubtraction u n t
  let d (j : ℕ) := iteratedDeriv j u 0 / (j ! : ℂ)
  have hR (j : ℕ) := remainderPairing_eq_integral_taylorSubtraction
    (hf.aestronglyMeasurable_remainder (j + 1))
    (integrableOn_pow_mul_norm_stieltjesRemainder hf (j + 1)) u
  have hstep (j : ℕ) :
      S j = a j * powPairing α j u + M ((j : ℂ) + 1) * d j + S (j + 1) := by
    have hp := powPairing_eq_integral_taylorSubtraction hf.alpha_pos hα j u
    have hMellin := hasMellin_stieltjesRemainder_of_lt_one hf hα hM j
    have hm : M ((j : ℂ) + 1) = ∫ t in Ioi (0 : ℝ), ((t ^ j : ℝ) : ℂ) * r (j + 1) t := by
      simpa [mellin, r, smul_eq_mul] using hMellin.2.symm
    have hi₀ := hp.2.const_mul (a j)
    have hi : IntegrableOn (fun t : ℝ => ((t ^ j : ℝ) : ℂ) * r (j + 1) t) (Ioi 0) := by
      simpa [MellinConvergent, r, smul_eq_mul] using hMellin.1
    dsimp only [S]
    rw [hp.1, hm, ← integral_const_mul, ← integral_mul_const]
    refine Eq.trans ?_ ((integral_add (hi₀.add (hi.mul_const (d j))) (hR j).2).trans ?_)
    swap
    · congr 1
      exact integral_add hi₀ (hi.mul_const (d j))
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hr : r j t = r (j + 1) t + a j * ((t ^ (-((j : ℝ) + α)) : ℝ) : ℂ) := by
      simp only [r, stieltjesRemainder_def, sum_range_succ]
      ring
    simp only [Pi.add_apply, d]
    rw [hr, stieltjesTaylorSubtraction_succ u j t, ofReal_pow]
    ring
  have hS₀ : S 0 = functionPairing f u := by
    simp [S, r, stieltjesRemainder_def, stieltjesTaylorSubtraction, functionPairing_def]
  have hsum (m : ℕ) : S 0 =
      ∑ s ∈ range m, a s * powPairing α s u + ∑ s ∈ range m, M ((s : ℂ) + 1) * d s + S m := by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, sum_range_succ, sum_range_succ, hstep m]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← hS₀, hsum (1 + m)]
  have he : S (1 + m) = remainderPairing (1 + m) (r (1 + m)) u := by
    simpa [S, r, Nat.add_comm] using (hR m).1.symm
  rw [he]
  congr 1
  have hI : Finset.Icc 1 (1 + m) = (range (1 + m)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨fun h => ⟨k - 1, by omega, by omega⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt hj⟩
  rw [sub_eq_add_neg, hI, sum_map, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [Function.Embedding.coeFn_mk, stieltjesDeltaCoeff_def, Nat.succ_sub_one,
    diracDerivPairing_def, d, Nat.cast_succ]
  have hs : (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j = -1 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]
    simp
  calc
    _ = -(((-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j) * M ((j : ℂ) + 1) * d j) := by
      rw [hs]
      ring
    _ = _ := by dsimp [d]; ring

/-- Differentiating a Taylor subtraction removes one degree. -/
private lemma hasDerivAt_stieltjesTaylorSubtraction_succ (u : SchwartzMap ℝ ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (stieltjesTaylorSubtraction u (n + 1))
      (stieltjesTaylorSubtraction (SchwartzMap.derivCLM ℝ ℂ u) n t) t := by
  let v := SchwartzMap.derivCLM ℝ ℂ u
  have hv : (v : ℝ → ℂ) = deriv u := by ext x; exact SchwartzMap.derivCLM_apply ℝ u x
  have hu : HasDerivAt (u : ℝ → ℂ) (v t) t := by
    rw [show v t = deriv u t from congrFun hv t]
    exact ((u.smooth 1).differentiable (by norm_num) t).hasDerivAt
  induction n with
  | zero =>
    convert hu.sub_const (u 0) using 1
    · ext x
      simp [stieltjesTaylorSubtraction]
    · simp [v, stieltjesTaylorSubtraction]
  | succ n ih =>
    let p : ℝ → ℂ := fun x => (x : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) u 0 / ((n + 1)! : ℂ)
    have hp : HasDerivAt p ((t : ℂ) ^ n * iteratedDeriv n v 0 / (n ! : ℂ)) t := by
      have hh := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow (n + 1)).mul_const
        (iteratedDeriv (n + 1) u 0 / ((n + 1)! : ℂ))
      convert hh using 1
      · ext x
        dsimp [p]
        ring
      · simp only [Nat.add_sub_cancel, hv, ← iteratedDeriv_succ', Nat.factorial_succ]
        push_cast
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simp only [ofRealCLM_apply, ofReal_one, mul_one]
        field_simp
    have h := ih.sub hp
    convert h using 1
    · ext x
      exact eq_sub_iff_add_eq.mpr (stieltjesTaylorSubtraction_succ u (n + 1) x).symm
    · exact eq_sub_iff_add_eq.mpr (stieltjesTaylorSubtraction_succ v n t).symm

/-- At the origin, the Taylor subtraction of degree `n` vanishes to order `n+1`. -/
private lemma exists_norm_stieltjesTaylorSubtraction_le_pow_succ (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ‖stieltjesTaylorSubtraction u (n + 1) t‖ ≤ C * t ^ (n + 1) := by
  obtain ⟨C, hC, hCu⟩ := u.decay 0 (n + 1)
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hCu
  refine ⟨C / n !, by positivity, fun t ht => ?_⟩
  rw [stieltjesTaylorSubtraction_succ_eq_integral u n ht, norm_mul, norm_inv, Complex.norm_natCast,
    ← intervalIntegral.integral_of_le ht.le]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => (((t - x) ^ n : ℝ) : ℂ) * iteratedDeriv (n + 1) u x)
    (a := 0) (b := t) (C := t ^ n * C) (fun x hx => by
      rw [uIoc_of_le ht.le] at hx
      rw [norm_mul, norm_real, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)]
      refine mul_le_mul ?_ (hCu x) (norm_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le) _)
  simp only [sub_zero, abs_of_pos ht] at hb
  calc
    _ ≤ (n ! : ℝ)⁻¹ * (t ^ n * C * t) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Schwartz derivatives are absolutely integrable on the positive ray. -/
private lemma integrableOn_norm_iteratedDeriv (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    IntegrableOn (fun x => ‖iteratedDeriv n u x‖) (Ioi 0) := by
  obtain ⟨C, _, hCu⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u n
  have hc : Continuous (iteratedDeriv n u) := (u.smooth n).continuous_iteratedDeriv n le_rfl
  have hmajor : IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
    refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (by norm_num)
      (by norm_num)).congr_fun
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only
    rw [Real.rpow_neg (by linarith), Real.rpow_two, add_comm]
  exact (hmajor.const_mul C).mono' hc.norm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => by
      rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
      exact hCu t ht))

/-- The order-`n` Taylor polynomial is the largest possible growth at infinity. -/
private lemma exists_norm_stieltjesTaylorSubtraction_le_pow (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ‖stieltjesTaylorSubtraction u (n + 1) t‖ ≤ C * t ^ n := by
  have hi := integrableOn_norm_iteratedDeriv u (n + 1)
  let A : ℝ := ∫ x in Ioi (0 : ℝ), ‖iteratedDeriv (n + 1) u x‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(A + 1) / n !, div_pos (add_pos_of_nonneg_of_pos hA zero_lt_one) (by positivity),
    fun t ht => ?_⟩
  rw [stieltjesTaylorSubtraction_succ_eq_integral u n ht, norm_mul, norm_inv, Complex.norm_natCast]
  have hb : (∫ x in Ioc (0 : ℝ) t, ‖(((t - x) ^ n : ℝ) : ℂ) * iteratedDeriv (n + 1) u x‖)
      ≤ t ^ n * A := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.mono_set Ioc_subset_Ioi_self).const_mul (t ^ n)) ?_).trans ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      dsimp only
      rw [norm_mul, norm_real, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le) _)
        (norm_nonneg _)
    · rw [integral_const_mul, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) t) => hx.1)
  calc
    _ ≤ (n ! : ℝ)⁻¹ * (t ^ n * A) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hb) (by positivity)
    _ = A / n ! * t ^ n := by ring
    _ ≤ _ := by gcongr; linarith

/-- Continuity of the Taylor-subtracted test function. -/
private lemma continuous_stieltjesTaylorSubtraction (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    Continuous (stieltjesTaylorSubtraction u n) := by
  have hu : Continuous (u : ℝ → ℂ) := (u.smooth 0).continuous
  unfold stieltjesTaylorSubtraction
  fun_prop

/-- Integrability of the extra Taylor subtraction against a singular power near zero. -/
private lemma integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc
    (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => stieltjesTaylorSubtraction u (n + 1) t / (t : ℂ) ^ (n + 1))
      (Ioc 0 1) := by
  obtain ⟨C, _, h⟩ := exists_norm_stieltjesTaylorSubtraction_le_pow_succ u n
  have hmeas : Measurable
      (fun t : ℝ => stieltjesTaylorSubtraction u (n + 1) t / (t : ℂ) ^ (n + 1)) :=
    (continuous_stieltjesTaylorSubtraction u _).measurable.div (by fun_prop)
  refine (integrableOn_const (C := C) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).mono'
    hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  have ht₀ := ht.1
  rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht₀.le, div_le_iff₀ (by positivity)]
  exact h t ht₀

/-- Integrability of the weighted Taylor subtraction above the cutoff. -/
private lemma integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi
    (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => stieltjesTaylorSubtraction u n t / (t : ℂ) ^ (n + 1)) (Ioi 1) := by
  have hmeas : Measurable
      (fun t : ℝ => stieltjesTaylorSubtraction u n t / (t : ℂ) ^ (n + 1)) :=
    (continuous_stieltjesTaylorSubtraction u _).measurable.div (by fun_prop)
  have h : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t →
      ‖stieltjesTaylorSubtraction u n t / (t : ℂ) ^ (n + 1)‖ ≤ C * t ^ (-2 : ℝ) := by
    cases n with
    | zero =>
      obtain ⟨C, hC, hCu⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u 0
      refine ⟨C, hC, fun t ht => ?_⟩
      have ht₀ := zero_lt_one.trans ht
      simp only [stieltjesTaylorSubtraction, range_zero, sum_empty, sub_zero, zero_add, pow_one]
      rw [norm_div, norm_real, Real.norm_of_nonneg ht₀.le, Real.rpow_neg ht₀.le, Real.rpow_two,
        ← div_eq_mul_inv]
      have hden : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      calc
        ‖u t‖ / t ≤ (C / (1 + t) ^ 2) / t :=
          div_le_div_of_nonneg_right (by simpa using hCu t ht₀) ht₀.le
        _ ≤ C / (1 + t) ^ 2 := div_le_self (by positivity) ht.le
        _ ≤ _ := div_le_div_of_nonneg_left hC.le (by positivity) hden
    | succ n =>
      obtain ⟨C, hC, hCu⟩ := exists_norm_stieltjesTaylorSubtraction_le_pow u n
      refine ⟨C, hC, fun t ht => ?_⟩
      have ht₀ := zero_lt_one.trans ht
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht₀.le,
        Real.rpow_neg ht₀.le, Real.rpow_two]
      calc
        _ ≤ (C * t ^ n) / t ^ (n + 1 + 1) :=
          div_le_div_of_nonneg_right (hCu t ht₀) (by positivity)
        _ = _ := by rw [pow_succ t (n + 1), pow_succ t n]; field_simp
  obtain ⟨C, _, hC⟩ := h
  exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul C).mono'
    hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall hC))

/-- Piecewise Taylor subtraction for the logarithmic Stieltjes pairing. -/
private def stieltjesLogTaylorKernel (u : SchwartzMap ℝ ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (if t ≤ 1 then stieltjesTaylorSubtraction u (n + 1) t else stieltjesTaylorSubtraction u n t) /
    (t : ℂ) ^ (n + 1)

/-- Split the logarithmic Taylor integral at the unit cutoff. -/
private lemma integral_stieltjesLogTaylorKernel_split (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel u n t) =
       (∫ t in Ioc (0 : ℝ) 1, stieltjesTaylorSubtraction u (n + 1) t / (t : ℂ) ^ (n + 1)) +
       ∫ t in Ioi (1 : ℝ), stieltjesTaylorSubtraction u n t / (t : ℂ) ^ (n + 1) := by
  have hlo : EqOn (fun t : ℝ => stieltjesTaylorSubtraction u (n + 1) t / (t : ℂ) ^ (n + 1))
      (stieltjesLogTaylorKernel u n) (Ioc 0 1) := fun t ht => by
    simp [stieltjesLogTaylorKernel, ht.2]
  have hhi : EqOn (fun t : ℝ => stieltjesTaylorSubtraction u n t / (t : ℂ) ^ (n + 1))
      (stieltjesLogTaylorKernel u n) (Ioi 1) := fun t (ht : 1 < t) => by
    simp [stieltjesLogTaylorKernel, not_le_of_gt ht]
  have hlow := (integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc u n).congr_fun hlo
    measurableSet_Ioc
  have hhigh := (integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi u n).congr_fun hhi
    measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hlow hhigh,
    setIntegral_congr_fun measurableSet_Ioc hlo.symm,
    setIntegral_congr_fun measurableSet_Ioi hhi.symm]

/-- Weighted Taylor subtraction used in integration by parts. -/
private def stieltjesLogTaylorPrimitive (u : SchwartzMap ℝ ℂ) (n m : ℕ) (t : ℝ) : ℂ :=
  -stieltjesTaylorSubtraction u (m + 1) t / (((n : ℂ) + 1) * (t : ℂ) ^ (n + 1))

/-- Derivative of the weighted Taylor subtraction. -/
private lemma hasDerivAt_stieltjesLogTaylorPrimitive (u : SchwartzMap ℝ ℂ) (n m : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stieltjesLogTaylorPrimitive u n m)
      (stieltjesTaylorSubtraction u (m + 1) t / (t : ℂ) ^ (n + 1 + 1) -
        (stieltjesTaylorSubtraction (SchwartzMap.derivCLM ℝ ℂ u) m t /
          (t : ℂ) ^ (n + 1)) / ((n : ℂ) + 1)) t := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have ht₀ := ofReal_ne_zero.mpr ht.ne'
  have hf := (hasDerivAt_stieltjesTaylorSubtraction_succ u m t).neg
  have hg := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow (n + 1)).const_mul ((n : ℂ) + 1)
  have h := hf.div hg (show ((n : ℂ) + 1) * (t : ℂ) ^ (n + 1) ≠ 0 from
    mul_ne_zero hn (pow_ne_zero _ ht₀))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.neg_apply, ofRealCLM_apply, ofReal_one, mul_one,
    Nat.add_sub_cancel]
  push_cast
  rw [pow_succ (t : ℂ) (n + 1), pow_succ (t : ℂ) n]
  field_simp
  ring

/-- Right-hand endpoint limit of the weighted Taylor subtraction at zero. -/
private lemma tendsto_stieltjesLogTaylorPrimitive_right (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    Tendsto (stieltjesLogTaylorPrimitive u n (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_norm_stieltjesTaylorSubtraction_le_pow_succ u (n + 1)
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hc : Tendsto (fun t : ℝ => C / ((n : ℝ) + 1) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C / ((n : ℝ) + 1) * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [stieltjesLogTaylorPrimitive, norm_div, norm_neg, norm_mul, norm_pow, norm_real, hn,
    Real.norm_of_nonneg ht.le, div_le_iff₀ (by positivity)]
  calc
    _ ≤ C * t ^ (n + 1 + 1) := h t ht
    _ = _ := by
      rw [pow_succ t (n + 1)]
      field_simp

/-- Limit of the weighted Taylor subtraction at infinity. -/
private lemma tendsto_stieltjesLogTaylorPrimitive_atTop (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    Tendsto (stieltjesLogTaylorPrimitive u n n) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_norm_stieltjesTaylorSubtraction_le_pow u n
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hc : Tendsto (fun t : ℝ => (C / ((n : ℝ) + 1)) / t) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [stieltjesLogTaylorPrimitive, norm_div, norm_neg, norm_mul, norm_pow, norm_real, hn,
    Real.norm_of_nonneg ht.le, div_le_iff₀ (by positivity)]
  calc
    _ ≤ C * t ^ n := h t ht
    _ = _ := by
      rw [pow_succ t n]
      field_simp

/-- Fundamental theorem of calculus on `(0, 1]`: if `F` has derivative `D` on `(0, ∞)`, tends to
`0` at `0+` and `D` is integrable on `(0, 1]`, then `∫_{(0,1]} D = F(1)`. -/
private lemma integral_Ioc_zero_one_eq_of_hasDerivAt {F D : ℝ → ℂ}
    (hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)) (hD : ∀ t : ℝ, 0 < t → HasDerivAt F (D t) t)
    (hInt : IntegrableOn D (Ioc 0 1)) : (∫ t in Ioc (0 : ℝ) 1, D t) = F 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun t ht => hD t ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hInt) hF
      ((hD 1 one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

/-- For a Schwartz function `u`, `t ↦ log t · u'(t)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_log_mul_deriv (u : SchwartzMap ℝ ℂ) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ) * deriv (u : ℝ → ℂ) t) (Ioi 0) := by
  obtain ⟨C, _, hCu⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u 1
  have hc : Continuous (deriv (u : ℝ → ℂ)) := (u.smooth 1).continuous_deriv (by norm_num)
  have hmeas : Measurable (fun t : ℝ => (Real.log t : ℂ)) := by fun_prop
  have hmaj : IntegrableOn (fun t : ℝ => |Real.log t| / (1 + t) ^ 2) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      (integrableOn_log_mul_inv_add_pow Complex.one_mem_slitPlane le_rfl).norm
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    have hcast : (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) := by simp
    rw [hcast, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_eq_abs, norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ t + 1), add_comm t, div_eq_mul_inv]
  refine (hmaj.const_mul C).mono'
    (hmeas.mul hc.measurable).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |Real.log t| * (C / (1 + t) ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa only [iteratedDeriv_one] using hCu t ht)
        (abs_nonneg _)
    _ = _ := by ring

/-- The first Taylor subtraction of a Schwartz function times `log t` tends to `0` at `0+`. -/
private lemma tendsto_stieltjesTaylorSubtraction_one_mul_log (u : SchwartzMap ℝ ℂ) :
    Tendsto (fun t : ℝ => stieltjesTaylorSubtraction u 1 t * (Real.log t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, h⟩ := exists_norm_stieltjesTaylorSubtraction_le_pow_succ u 0
  have hp : Tendsto (fun t : ℝ => C * |t * Real.log t|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C * |t * Real.log t|) :=
      continuous_const.mul (continuous_abs.comp Real.continuous_mul_log)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hp
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
  calc
    _ ≤ (C * t) * |Real.log t| := mul_le_mul_of_nonneg_right
      (by simpa using h t ht) (abs_nonneg _)
    _ = _ := by ring

/-- A Schwartz function times `log t` tends to `0` at infinity. -/
private lemma tendsto_mul_log_atTop (u : SchwartzMap ℝ ℂ) :
    Tendsto (fun t : ℝ => u t * (Real.log t : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedDeriv_le_div_one_add_sq u 0
  have hp : Tendsto (fun t : ℝ => C * (Real.log t / t)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using tendsto_const_nhds.mul ht
  refine squeeze_zero_norm' ?_ hp
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht₀ := zero_lt_one.trans ht
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have hden : t ≤ (1 + t) ^ 2 := by nlinarith
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hlt]
  calc
    _ ≤ (C / (1 + t) ^ 2) * Real.log t :=
      mul_le_mul_of_nonneg_right (by simpa using h t ht₀) hlt
    _ ≤ (C / t) * Real.log t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le ht₀ hden) hlt
    _ = _ := by ring

/-- The case `n = 0` of `integral_stieltjesLogTaylorKernel_eq`, by integration by parts against
`log t` on `(0, 1]` and on `(1, ∞)`. -/
private lemma integral_stieltjesLogTaylorKernel_zero (u : SchwartzMap ℝ ℂ) :
    (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel u 0 t) =
      logPowPairing 0 u + (harmonic 0 : ℂ) * (iteratedDeriv 0 u 0 / (0 ! : ℂ)) := by
  let L : ℝ → ℂ := fun t => stieltjesTaylorSubtraction u 1 t * (Real.log t : ℂ)
  let H : ℝ → ℂ := fun t => u t * (Real.log t : ℂ)
  let D : ℝ → ℂ := fun t => (Real.log t : ℂ) * deriv (u : ℝ → ℂ) t
  have hlo := integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc u 0
  have hhi := integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi u 0
  have hD : IntegrableOn D (Ioi 0) := integrableOn_log_mul_deriv u
  have hLD (t : ℝ) (ht : 0 < t) :
      HasDerivAt L (stieltjesTaylorSubtraction u 1 t / (t : ℂ) + D t) t := by
    have h := (hasDerivAt_stieltjesTaylorSubtraction_succ u 0 t).mul
      (Real.hasDerivAt_log ht.ne').ofReal_comp
    refine h.congr_deriv ?_
    simp [stieltjesTaylorSubtraction, D, SchwartzMap.derivCLM_apply, div_eq_mul_inv]
    ring
  have hHD (t : ℝ) (ht : 0 < t) : HasDerivAt H (u t / (t : ℂ) + D t) t := by
    have hu := ((u.smooth 1).differentiable (by norm_num) t).hasDerivAt
    have h := hu.mul (Real.hasDerivAt_log ht.ne').ofReal_comp
    refine h.congr_deriv ?_
    simp only [D, ofReal_inv, div_eq_mul_inv]
    ring
  have iLo : IntegrableOn (fun t : ℝ => stieltjesTaylorSubtraction u 1 t / (t : ℂ)) (Ioc 0 1) :=
    by simpa using hlo
  have iHi : IntegrableOn (fun t : ℝ => u t / (t : ℂ)) (Ioi 1) :=
    by simpa [stieltjesTaylorSubtraction] using hhi
  have dLo : IntegrableOn D (Ioc 0 1) := hD.mono_set Ioc_subset_Ioi_self
  have dHi : IntegrableOn D (Ioi 1) := hD.mono_set (Ioi_subset_Ioi zero_le_one)
  have hL' := integral_Ioc_zero_one_eq_of_hasDerivAt (F := L)
    (tendsto_stieltjesTaylorSubtraction_one_mul_log u) hLD (iLo.add dLo)
  have hH' := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 1) (fun t (ht : t ∈ Ici (1 : ℝ)) => hHD t (zero_lt_one.trans_le ht))
    (iHi.add dHi) (tendsto_mul_log_atTop u)
  rw [integral_add iLo dLo, show L 1 = 0 by simp [L]] at hL'
  rw [integral_add iHi dHi, show H 1 = 0 by simp [H], sub_zero] at hH'
  rw [integral_stieltjesLogTaylorKernel_split, logPowPairing_def]
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    harmonic_zero, Rat.cast_zero, zero_mul, add_zero, iteratedDeriv_one]
  rw [← show D = (fun t : ℝ => (Real.log t : ℂ) * deriv (u : ℝ → ℂ) t) from rfl,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi dLo dHi]
  have hT₀ : stieltjesTaylorSubtraction u 0 = (u : ℝ → ℂ) := by
    ext t
    simp [stieltjesTaylorSubtraction]
  rw [hT₀]
  linear_combination hL' + hH'

/-- Integration by parts step for the subtracted logarithmic kernel: the integral at order
`n + 1` is the integral at order `n` for `u'`, divided by `n + 1`, plus the boundary term
`u^{(n+1)}(0) / ((n + 1)! (n + 1))`. -/
private lemma integral_stieltjesLogTaylorKernel_succ (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel u (n + 1) t) =
      (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel (SchwartzMap.derivCLM ℝ ℂ u) n t) /
          ((n : ℂ) + 1) +
        iteratedDeriv (n + 1) u 0 / ((n + 1)! : ℂ) / ((n : ℂ) + 1) := by
  let v := SchwartzMap.derivCLM ℝ ℂ u
  let A : ℂ := (n : ℂ) + 1
  have iLo := integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc u (n + 1)
  have iHi := integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi u (n + 1)
  have ivLo := integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc v n
  have ivHi := integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi v n
  have hL := integral_Ioc_zero_one_eq_of_hasDerivAt
    (F := stieltjesLogTaylorPrimitive u n (n + 1))
    (tendsto_stieltjesLogTaylorPrimitive_right u n)
    (fun t ht => hasDerivAt_stieltjesLogTaylorPrimitive u n (n + 1) ht)
    (iLo.sub (ivLo.div_const A))
  have hH := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
    (fun t (ht : t ∈ Ici (1 : ℝ)) => hasDerivAt_stieltjesLogTaylorPrimitive u n n
      (zero_lt_one.trans_le ht))
    (iHi.sub (ivHi.div_const A)) (tendsto_stieltjesLogTaylorPrimitive_atTop u n)
  rw [integral_sub iLo (ivLo.div_const A), integral_div] at hL
  rw [integral_sub iHi (ivHi.div_const A), integral_div, zero_sub] at hH
  have hbd : stieltjesLogTaylorPrimitive u n (n + 1) 1 -
      stieltjesLogTaylorPrimitive u n n 1 =
      iteratedDeriv (n + 1) u 0 / ((n + 1)! : ℂ) / A := by
    simp only [stieltjesLogTaylorPrimitive, ofReal_one, one_pow, mul_one]
    rw [stieltjesTaylorSubtraction_succ u (n + 1) 1]
    simp only [ofReal_one, one_pow, one_mul]
    ring
  rw [integral_stieltjesLogTaylorKernel_split, integral_stieltjesLogTaylorKernel_split]
  linear_combination hL + hH + hbd

/-- The subtracted logarithmic power pairing differs from the distributional normalization by
the harmonic-number term at the origin. -/
private lemma integral_stieltjesLogTaylorKernel_eq (u : SchwartzMap ℝ ℂ) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel u n t) =
      logPowPairing n u + (harmonic n : ℂ) * (iteratedDeriv n u 0 / (n ! : ℂ)) := by
  induction n generalizing u with
  | zero => exact integral_stieltjesLogTaylorKernel_zero u
  | succ n ih =>
    have hA : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hv : (SchwartzMap.derivCLM ℝ ℂ u : ℝ → ℂ) = deriv u := by
      ext x; exact SchwartzMap.derivCLM_apply ℝ u x
    rw [integral_stieltjesLogTaylorKernel_succ, ih, logPowPairing_def, logPowPairing_def, hv,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ', harmonic_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- DLMF 2.6.20 (with 2.6.21): for `α = 1` and `n ≥ 1`,
`⟨f, φ⟩ = ∑_{s<n} a_s ⟨t^{-s-1}, φ⟩ - ∑_{s=1}^{n} d_s ⟨δ^{(s-1)}, φ⟩ + ⟨f_n, φ⟩`
for every Schwartz function `φ`, with `d_{s+1}` as in 2.6.21. In the language of
distributions this is DLMF 2.6.42. -/
@[dlmf 2.6.E20, dlmf 2.6.E42]
theorem functionPairing_eq_of_eq_one {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M)
    {n : ℕ} (hn : 1 ≤ n) (u : SchwartzMap ℝ ℂ) :
    functionPairing f u =
      ∑ s ∈ range n, a s * logPowPairing s u -
        ∑ s ∈ range n, stieltjesLogDeltaCoeff M a s * diracDerivPairing s u +
        remainderPairing n (stieltjesRemainder f 1 a n) u := by
  let r (n : ℕ) := stieltjesRemainder f 1 a n
  let S (n : ℕ) := ∫ t in Ioi (0 : ℝ), r n t * stieltjesTaylorSubtraction u n t
  let d (j : ℕ) := iteratedDeriv j u 0 / (j ! : ℂ)
  have hR (j : ℕ) := remainderPairing_eq_integral_taylorSubtraction
    (hf.aestronglyMeasurable_remainder (j + 1))
    (integrableOn_pow_mul_norm_stieltjesRemainder hf (j + 1)) u
  have hstep (j : ℕ) :
      S j = a j * logPowPairing j u +
        (a j * (harmonic j : ℂ) + stieltjesLogCoeff M a j) * d j + S (j + 1) := by
    let g := stieltjesLogRemainder f a j
    have hMellin := hasMellin_stieltjesLogRemainder hf hM j
    have hm : stieltjesLogCoeff M a j = ∫ t in Ioi (0 : ℝ), ((t ^ j : ℝ) : ℂ) * g t := by
      simpa [mellin, g, smul_eq_mul] using hMellin.2.symm
    have hi : IntegrableOn (fun t : ℝ => ((t ^ j : ℝ) : ℂ) * g t) (Ioi 0) := by
      simpa [MellinConvergent, g, smul_eq_mul] using hMellin.1
    have hk : IntegrableOn (stieltjesLogTaylorKernel u j) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_stieltjesTaylorSubtraction_succ_div_pow_Ioc u j).congr_fun
          (fun t ht => ?_) measurableSet_Ioc
        simp [stieltjesLogTaylorKernel, ht.2]
      · refine (integrableOn_stieltjesTaylorSubtraction_div_pow_Ioi u j).congr_fun
          (fun t (ht : 1 < t) => ?_) measurableSet_Ioi
        simp [stieltjesLogTaylorKernel, not_le_of_gt ht]
    have hcalc :
        S j = a j * (∫ t in Ioi (0 : ℝ), stieltjesLogTaylorKernel u j t) +
          stieltjesLogCoeff M a j * d j + S (j + 1) := by
      dsimp only [S]
      rw [hm, ← integral_const_mul, ← integral_mul_const]
      have hkernel := hk.const_mul (a j)
      refine Eq.trans ?_ ((integral_add (hkernel.add (hi.mul_const (d j))) (hR j).2).trans ?_)
      swap
      · congr 1
        exact integral_add (hk.const_mul (a j)) (hi.mul_const (d j))
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have hr : r j t = r (j + 1) t + a j * ((t ^ (-((j : ℝ) + 1)) : ℝ) : ℂ) := by
        simp only [r, stieltjesRemainder_def, sum_range_succ]
        ring
      have hp : ((t ^ (-((j : ℝ) + 1)) : ℝ) : ℂ) = ((t : ℂ) ^ (j + 1))⁻¹ := by
        rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by simp, Real.rpow_neg ht.le,
          Real.rpow_natCast, ofReal_inv, ofReal_pow]
      have hU := stieltjesTaylorSubtraction_succ u j t
      simp only [Pi.add_apply, g, stieltjesLogRemainder_def, stieltjesLogTaylorKernel]
      rw [ofReal_pow, hr, hp]
      split_ifs
      · rw [hU, show stieltjesRemainder f 1 a j t = _ from hr, hp]
        dsimp only [r, d]
        ring
      · rw [hU]
        dsimp only [r, d]
        ring
    rw [hcalc, integral_stieltjesLogTaylorKernel_eq]
    dsimp [d]
    ring
  have hS₀ : S 0 = functionPairing f u := by
    simp [S, r, stieltjesRemainder_def, stieltjesTaylorSubtraction, functionPairing_def]
  have hsum (m : ℕ) : S 0 =
      ∑ s ∈ range m, a s * logPowPairing s u +
        ∑ s ∈ range m, (a s * (harmonic s : ℂ) + stieltjesLogCoeff M a s) * d s + S m := by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, sum_range_succ, sum_range_succ, hstep m]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← hS₀, hsum (1 + m)]
  have he : S (1 + m) = remainderPairing (1 + m) (r (1 + m)) u := by
    simpa [S, r, Nat.add_comm] using (hR m).1.symm
  rw [he]
  congr 1
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [stieltjesLogDeltaCoeff_def, diracDerivPairing_def, d]
  have hs : (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j = -1 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]
    simp
  calc
    _ = -(((-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j) *
        ((a j * (harmonic j : ℂ) + stieltjesLogCoeff M a j) * d j)) := by
      rw [hs]
      ring
    _ = _ := by dsimp [d]; ring

end DLMF.AsymptoticApproximations
