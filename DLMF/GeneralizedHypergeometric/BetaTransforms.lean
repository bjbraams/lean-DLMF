/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.PrincipalBetaTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.GaussCoefficients
import DLMF.Hypergeometric.EulerIntegral
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Beta transforms of finite hypergeometric expressions

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 8,
(8.7)–(8.14). The coefficient formula evaluates each finite transformed expression
explicitly, including polynomial prefactors and powers of `1-t`.

## Main results

* `value_def`: The defining normalized integral of Rao–Lakshminarayanan §8
* `value_monomial_mul_one_sub`: Beta moments of two monomials, Rao–Lakshminarayanan (8.11)–(8.13),
  Rao–Lakshminarayanan §8
* `value_polynomial`: Finite polynomial evaluation under the beta transform, Rao–Lakshminarayanan
  (8.11)–(8.13)
* `value_finite_hypergeometric`
* `erdelyi_first`: Erdélyi's first product integral, Rao–Lakshminarayanan (8.7)
* `erdelyi_second`: Erdélyi's second product integral, Rao–Lakshminarayanan (8.8)
* `erdelyi_threeF2`: Erdélyi's `₃F₂` integral with the beta weight `t^(n-1)`
-/

public noncomputable section
open Complex MeasureTheory Finset
open Set (Icc)
open scoped Nat
namespace DLMF.Hypergeometric.BetaTransform

/-- The normalized beta transform, Rao–Lakshminarayanan (8.11)–(8.13). Its analytic domain is `0 <
Re d < Re e` and the weighted
integrand must be integrable; the formula itself uses the totalized integral. -/
@[expose]
def value (d e : ℂ) (f : ℝ → ℂ) : ℂ :=
  Gamma e / (Gamma d * Gamma (e - d)) *
    ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * f t

/-- The defining normalized integral of Rao–Lakshminarayanan §8. -/
theorem value_def (d e : ℂ) (f : ℝ → ℂ) :
    value d e f = Gamma e / (Gamma d * Gamma (e - d)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * f t := rfl

/-- Beta moments of two monomials, Rao–Lakshminarayanan (8.11)–(8.13). -/
theorem value_monomial_mul_one_sub {d e : ℂ} (hd : 0 < d.re)
    (hed : 0 < (e - d).re) (k l : ℕ) :
    value d e (fun t => (t : ℂ) ^ k * (1 - t : ℂ) ^ l) =
      pochhammer d k * pochhammer (e - d) l / pochhammer e (k + l) := by
  have hek : 0 < e.re := by
    rw [sub_re] at hed
    linarith
  have hdk : 0 < (d + (k : ℂ)).re := by
    simp only [add_re, natCast_re]
    positivity
  have hedl : 0 < (e - d + (l : ℂ)).re := by
    simp only [add_re, natCast_re]
    positivity
  have hsum : (d + (k : ℂ)) + (e - d + (l : ℂ)) = e + (k + l : ℕ) := by
    push_cast
    ring
  have hb : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
      ((t : ℂ) ^ k * (1 - t : ℂ) ^ l)) = betaIntegral (d + k) (e - d + l) := by
    unfold betaIntegral
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
    have h₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have h₁ : 1 - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
    rw [show d + (k : ℂ) - 1 = (d - 1) + k by ring,
      show e - d + (l : ℂ) - 1 = (e - d - 1) + l by ring, cpow_add _ _ h₀, cpow_add _ _ h₁,
      cpow_natCast, cpow_natCast]
    ring
  have hp (x : ℂ) (hx : 0 < x.re) (n : ℕ) :
      pochhammer x n = Gamma (x + n) / Gamma x := by
    rw [Gamma_add_nat_div_Gamma_eq x (Complex.ne_neg_natCast_of_re_pos hx)]
  rw [value, hb, betaIntegral_eq_Gamma_mul_div _ _ hdk hedl, hsum, hp d hd,
     hp (e - d) hed, hp e hek]
  have hE := Gamma_ne_zero_of_re_pos hek
  have hD := Gamma_ne_zero_of_re_pos hd
  have hED := Gamma_ne_zero_of_re_pos hed
  have hEkl : Gamma (e + (k + l : ℕ)) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [add_re, natCast_re]
    positivity)
  field_simp [hE, hD, hED, hEkl]

/-- The beta weight written as a set integral over `(0, 1)`. -/
theorem value_eq_integral (d e : ℂ) (f : ℝ → ℂ) :
    value d e f = Gamma e / (Gamma d * Gamma (e - d)) *
      ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * f t := by
  rw [value_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- On `(0, 1)` the norm of the complex beta weight times a monomial is the real beta weight
with the real parts of the exponents. -/
theorem norm_weight {d e : ℂ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k l : ℕ) :
    ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * ((t : ℂ) ^ k * (1 - t : ℂ) ^ l)‖ =
      (t : ℂ) ^ ((d.re : ℂ) - 1) * (1 - t : ℂ) ^ ((e.re : ℂ) - d.re - 1) *
        ((t : ℂ) ^ k * (1 - t : ℂ) ^ l) := by
  have h1 : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rw [h1, show (d.re : ℂ) - 1 = ((d.re - 1 : ℝ) : ℂ) by push_cast; ring,
    show (e.re : ℂ) - d.re - 1 = ((e.re - d.re - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ht.1.le, ← ofReal_cpow ht1.le]
  simp only [norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos ht.1,
    norm_cpow_eq_rpow_re_of_pos ht1, norm_real, Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg ht1.le, sub_re, one_re]
  push_cast
  ring

/-- Termwise beta transform of a series of monomials `t^(k n) (1-t)^(l n)` over a countable
index, under summability of the beta moments taken with the real parts of the parameters. -/
theorem hasSum_value_tsum {d e : ℂ} (hd : 0 < d.re) (hed : 0 < (e - d).re)
    {ι : Type*} [Countable ι] (h : ι → ℂ) (k l : ι → ℕ)
    (hs : Summable fun n => ‖h n‖ * ‖pochhammer (d.re : ℂ) (k n) *
      pochhammer ((e.re : ℂ) - d.re) (l n) / pochhammer (e.re : ℂ) (k n + l n)‖) :
    HasSum (fun n => h n * (pochhammer d (k n) * pochhammer (e - d) (l n) /
        pochhammer e (k n + l n)))
      (value d e fun t => ∑' n, h n * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))) := by
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ → ℂ, F = fun (n : ι) (t : ℝ) => h n * ((t : ℂ) ^ (d - 1) *
      (1 - t : ℂ) ^ (e - d - 1) * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))) := ⟨_, rfl⟩
  have hdr : 0 < ((d.re : ℂ)).re := by simpa using hd
  have hedr : 0 < ((e.re : ℂ) - d.re).re := by simpa using hed
  have hK : Gamma e / (Gamma d * Gamma (e - d)) ≠ 0 := by
    have he : 0 < e.re := by rw [sub_re] at hed; linarith
    exact div_ne_zero (Gamma_ne_zero_of_re_pos he)
      (mul_ne_zero (Gamma_ne_zero_of_re_pos hd) (Gamma_ne_zero_of_re_pos hed))
  have hKr : Gamma (e.re : ℂ) / (Gamma (d.re : ℂ) * Gamma ((e.re : ℂ) - d.re)) ≠ 0 := by
    have he : 0 < ((e.re : ℂ)).re := by simp; rw [sub_re] at hed; linarith
    exact div_ne_zero (Gamma_ne_zero_of_re_pos he)
      (mul_ne_zero (Gamma_ne_zero_of_re_pos hdr) (Gamma_ne_zero_of_re_pos hedr))
  have hWi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1))
      (Set.Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent hd hed)
  have hFi (n : ι) : Integrable (F n) (volume.restrict (Set.Ioo 0 1)) := by
    have hMc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n)) (Set.Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    rw [hF]
    exact (hWi.mul_continuousOn_of_subset hMc measurableSet_Ioo isCompact_Icc
      Set.Ioo_subset_Icc_self).const_mul (h n)
  have hint (n : ι) : ∫ t in Set.Ioo (0 : ℝ) 1, F n t = h n * ((pochhammer d (k n) *
      pochhammer (e - d) (l n) / pochhammer e (k n + l n)) /
        (Gamma e / (Gamma d * Gamma (e - d)))) := by
    have hv := value_monomial_mul_one_sub hd hed (k n) (l n)
    rw [value_eq_integral] at hv
    rw [← hv, mul_div_cancel_left₀ _ hK, hF, integral_const_mul]
  have hintr (n : ι) : ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ = ‖h n‖ * ‖pochhammer (d.re : ℂ) (k n) *
      pochhammer ((e.re : ℂ) - d.re) (l n) / pochhammer (e.re : ℂ) (k n + l n)‖ /
        ‖Gamma (e.re : ℂ) / (Gamma (d.re : ℂ) * Gamma ((e.re : ℂ) - d.re))‖ := by
    have hv := value_monomial_mul_one_sub hdr hedr (k n) (l n)
    rw [value_eq_integral] at hv
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ ((d.re : ℂ) - 1) *
        (1 - t : ℂ) ^ ((e.re : ℂ) - d.re - 1) * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n)) =
        ((‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
          ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ : ℝ) : ℂ) := fun t ht => by
      rw [norm_weight ht]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_complex_ofReal] at hv
    have hnn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
        ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ = ‖h n‖ * ∫ t in Set.Ioo (0 : ℝ) 1,
          ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
            ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ := by
          rw [← integral_const_mul, hF]; simp only [norm_mul]
      _ = _ := by
          rw [← hv, norm_mul, norm_real, Real.norm_of_nonneg hnn]
          have := norm_ne_zero_iff.mpr hKr
          field_simp
  have hsum : Summable fun n => ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ := by
    simp only [hintr]
    exact hs.div_const _
  have hval : value d e (fun t => ∑' n, h n * ((t : ℂ) ^ (k n) *
      (1 - t : ℂ) ^ (l n))) =
      Gamma e / (Gamma d * Gamma (e - d)) * ∑' n, ∫ t in Set.Ioo (0 : ℝ) 1, F n t := by
    rw [value_eq_integral, integral_tsum_of_summable_integral_norm hFi hsum]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [← tsum_mul_left, hF]
    refine tsum_congr fun n => ?_
    ring
  have hsI : Summable fun n => ∫ t in Set.Ioo (0 : ℝ) 1, F n t :=
    Summable.of_norm_bounded hsum fun n => norm_integral_le_integral_norm _
  rw [hval]
  convert (hsI.hasSum.mul_left (Gamma e / (Gamma d * Gamma (e - d)))) using 1
  funext n
  rw [hint]
  generalize Gamma e / (Gamma d * Gamma (e - d)) = K at hK ⊢
  field_simp

/-- Two functions that agree on `(0, 1)` have the same beta transform. -/
theorem value_congr {d e : ℂ} {f g : ℝ → ℂ}
    (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    value d e f = value d e g := by
  rw [value_eq_integral, value_eq_integral]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hfg t ht]

/-- Finite polynomial evaluation under the beta transform,
Rao–Lakshminarayanan (8.11)–(8.13). -/
theorem value_polynomial {d e : ℂ} (hd : 0 < d.re) (hed : 0 < (e - d).re)
    (P : Polynomial ℂ) :
    value d e (fun t => P.eval (t : ℂ)) =
      ∑ k ∈ P.support, P.coeff k * pochhammer d k / pochhammer e k := by
  let W (t : ℝ) := (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1)
  have hW : IntervalIntegrable W volume 0 1 := betaIntegral_convergent hd hed
  have hterm (k : ℕ) :
      IntervalIntegrable (fun t : ℝ => W t * (P.coeff k * (t : ℂ) ^ k)) volume 0 1 :=
    hW.mul_continuousOn (show Continuous (fun t : ℝ => P.coeff k * (t : ℂ) ^ k) by
      fun_prop).continuousOn
  have hp (t : ℝ) : W t * P.eval (t : ℂ) =
      ∑ k ∈ P.support, W t * (P.coeff k * (t : ℂ) ^ k) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, mul_sum]
  unfold value
  change Gamma e / (Gamma d * Gamma (e - d)) * (∫ t : ℝ in (0 : ℝ)..1, W t * P.eval (t : ℂ)) = _
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum (fun k _ => hterm k), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk : value d e (fun t : ℝ => (t : ℂ) ^ k) = pochhammer d k / pochhammer e k := by
    simpa only [pow_zero, mul_one, pochhammer_zero, Nat.add_zero] using
      value_monomial_mul_one_sub hd hed k 0
  have hI : (∫ t : ℝ in (0 : ℝ)..1, W t * (P.coeff k * (t : ℂ) ^ k)) =
      P.coeff k * (∫ t : ℝ in (0 : ℝ)..1, W t * (t : ℂ) ^ k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [mul_div_assoc, ← hk, value, hI]
  change Gamma e / (Gamma d * Gamma (e - d)) * (P.coeff k * _) =
    P.coeff k * (Gamma e / (Gamma d * Gamma (e - d)) * (∫ t : ℝ in (0 : ℝ)..1, W t * (t : ℂ) ^ k))
  ring

/-- Master coefficient evaluation for every finite transformed expression,
Rao–Lakshminarayanan §§8.4–8.5.07: the beta transform `value d e` of
`P(t) (1 - t)^λ` times the truncated series `∑_{k ≤ N} c_k (κ t^r/(1 - t)^s)^k` is the double sum
of `P_j κ^k c_k Γ(e) Γ(d + r k + j) Γ(e - d + λ - s k) /
(Γ(d) Γ(e - d) Γ(e + λ + (r - s) k + j))`, for `0 < re d` and
`0 < re (e - d + λ - s k)` for every `k ≤ N`.

Stronger than Rao–Lakshminarayanan, who also assume `0 < re (e - d)` and that the lower
Pochhammer products do not vanish; the identity of finite sums holds without them. -/
theorem value_finite_hypergeometric (A B : Multiset ℂ) (P : Polynomial ℂ)
    (N r s : ℕ) (κ lam d e : ℂ)
    (hd : 0 < d.re)
    (hint : ∀ k ≤ N, 0 < (e - d + lam - s * k).re) :
    value d e (fun t => P.eval (t : ℂ) * (1 - t : ℂ) ^ lam *
      generalizedHypergeometricTruncated N A B
        (κ * (t : ℂ) ^ r / (1 - t : ℂ) ^ s)) =
      ∑ j ∈ P.support, ∑ k ∈ range (N + 1),
        P.coeff j * κ ^ k * generalizedHypergeometricCoeff A B k *
          (Gamma e * Gamma (d + r * k + j) * Gamma (e - d + lam - s * k) /
            (Gamma d * Gamma (e - d) * Gamma (e + lam + ((r : ℂ) - s) * k + j))) := by
  let W (t : ℝ) := (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1)
  let K (t : ℝ) := κ * (t : ℂ) ^ r / (1 - t : ℂ) ^ s
  let A₀ (j k : ℕ) := P.coeff j * κ ^ k * generalizedHypergeometricCoeff A B k
  let U (j k : ℕ) (t : ℝ) := (t : ℂ) ^ (d + r * k + j - 1) *
    (1 - t : ℂ) ^ (e - d + lam - s * k - 1)
  have hdjk (j k : ℕ) : 0 < (d + (r : ℂ) * k + j).re := by
    simp only [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    positivity
  have hI (j k : ℕ) (hk : k ≤ N) :
      IntervalIntegrable (fun t : ℝ => A₀ j k * U j k t) volume 0 1 :=
    (betaIntegral_convergent (hdjk j k) (hint k hk)).const_mul (A₀ j k)
  have heq (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
      W t * (P.eval (t : ℂ) * (1 - t : ℂ) ^ lam *
          generalizedHypergeometricTruncated N A B (K t)) =
        ∑ j ∈ P.support, ∑ k ∈ range (N + 1), A₀ j k * U j k t := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, generalizedHypergeometricTruncated]
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have ht₁ : 1 - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
    dsimp only [W, K, A₀, U]
    rw [show d + (r : ℂ) * k + j - 1 = (d - 1) + (r * k : ℕ) + j by push_cast; ring,
      show e - d + lam - (s : ℂ) * k - 1 =
        (e - d - 1) + lam - (s * k : ℕ) by push_cast; ring,
      cpow_add _ _ ht₀, cpow_add _ _ ht₀,
      cpow_sub ((e - d - 1) + lam) ((s * k : ℕ) : ℂ) ht₁,
      cpow_add (e - d - 1) lam ht₁,
      cpow_natCast, cpow_natCast, cpow_natCast,
      div_pow, mul_pow, ← pow_mul, ← pow_mul]
    simp only [div_eq_mul_inv]
    ring
  have hIj (j : ℕ) :
      IntervalIntegrable (fun t : ℝ => ∑ k ∈ range (N + 1), A₀ j k * U j k t) volume 0 1 := by
    have hh := IntervalIntegrable.sum (range (N + 1)) (fun k hk =>
      hI j k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    convert hh using 1
    funext t
    exact (Finset.sum_apply (M := fun _ : ℝ => ℂ) t (range (N + 1))
      (fun k t => A₀ j k * U j k t)).symm
  unfold value
  change Gamma e / (Gamma d * Gamma (e - d)) *
    (∫ t : ℝ in (0 : ℝ)..1, W t * (P.eval (t : ℂ) * (1 - t : ℂ) ^ lam *
      generalizedHypergeometricTruncated N A B (K t))) = _
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one heq,
    intervalIntegral.integral_finsetSum (fun j _ => hIj j), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun k hk =>
    hI j k (Nat.lt_succ_iff.mp (mem_range.mp hk))), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul]
  change Gamma e / (Gamma d * Gamma (e - d)) * (A₀ j k *
    betaIntegral (d + r * k + j) (e - d + lam - s * k)) = _
  rw [betaIntegral_eq_Gamma_mul_div _ _ (hdjk j k) (hint k (Nat.lt_succ_iff.mp (mem_range.mp hk))),
    show d + (r : ℂ) * k + ↑j + (e - d + lam - (s : ℂ) * k) =
      e + lam + ((r : ℂ) - s) * k + j by ring]
  dsimp only [A₀]
  ring

/-- The transformed arguments in Erdélyi’s integral lie inside the unit disk. -/
private theorem norm_erdelyi_arguments_lt_one {z : ℂ} (hz : ‖z‖ < 1 / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖z * (t : ℂ)‖ < 1 ∧ ‖z * (1 - (t : ℂ)) / (1 - z * t)‖ < 1 := by
  have h₀ : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.2
  have h₁ : ‖z * (1 - (t : ℂ))‖ ≤ ‖z‖ := by
    rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [ht.1])
  have hd : 1 - ‖z * (t : ℂ)‖ ≤ ‖1 - z * t‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z * t)
  refine ⟨by linarith, ?_⟩
  rw [norm_div, div_lt_one (by linarith)]
  linarith

/-- Convert a regularized product integral to the normalized beta transform of
ordinary Gauss functions in the disk where both factors are given by their series. -/
private theorem ordinary_eq_value_of_regularized_product
    (a b c m p q α u e : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hreg : LowerParametersRegular {c, m, c - m})
    (h : regularizedGaussHypergeometric a b c z =
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (m - 1) * (1 - t : ℂ) ^ (c - m - 1) *
        (1 - z * t) ^ e * regularizedGaussHypergeometric p q m (z * t) *
        regularizedGaussHypergeometric α u (c - m) (z * (1 - t) / (1 - z * t))) :
    ordinaryHypergeometric a b c z = value m c (fun t =>
      (1 - z * t) ^ e * ordinaryHypergeometric p q m (z * t) *
        ordinaryHypergeometric α u (c - m) (z * (1 - t) / (1 - z * t))) := by
  have hz' : ‖z‖ < 1 := hz.trans (by norm_num)
  have hc : ∀ n : ℕ, c ≠ -n := hreg c (by simp)
  have hm' : ∀ n : ℕ, m ≠ -n := hreg m (by simp)
  have hcm' : ∀ n : ℕ, c - m ≠ -n := hreg (c - m) (by simp)
  let W : ℝ → ℂ := fun t => (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (c - m - 1)
  let P : ℝ → ℂ := fun t => (1 - z * (t : ℂ)) ^ e
  let E : ℝ → ℂ := fun t => z * (1 - (t : ℂ)) / (1 - z * t)
  let F : ℝ → ℂ := fun t => regularizedGaussHypergeometric p q m (z * t)
  let G : ℝ → ℂ := fun t =>
    regularizedGaussHypergeometric α u (c - m) (E t)
  change regularizedGaussHypergeometric a b c z =
    (∫ t in (0 : ℝ)..1, W t * P t * F t * G t) at h
  have hI :
      (∫ t : ℝ in (0 : ℝ)..1, W t * (P t *
        ordinaryHypergeometric p q m (z * t) *
        ordinaryHypergeometric α u (c - m) (E t))) =
      (Gamma m * Gamma (c - m)) * (∫ t in (0 : ℝ)..1, W t * P t * F t * G t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h₁, h₂⟩ := norm_erdelyi_arguments_lt_one hz ht
    dsimp only [F, G]
    rw [ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hm' h₁,
      ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hcm' h₂]
    ring
  change ordinaryHypergeometric a b c z =
    Gamma c / (Gamma m * Gamma (c - m)) *
      ∫ t : ℝ in (0 : ℝ)..1, W t * (P t *
        ordinaryHypergeometric p q m (z * t) *
        ordinaryHypergeometric α u (c - m) (E t))
  rw [hI, ← h, ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hc hz']
  field_simp [Gamma_ne_zero hm', Gamma_ne_zero hcm']

/-- Erdélyi's first product integral, Rao–Lakshminarayanan (8.7).
All variable powers use the principal branch near the origin. -/
theorem erdelyi_first (a b c m l : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hm : 0 < m.re) (hcm : 0 < (c - m).re)
    (hreg : LowerParametersRegular {c, m, c - m}) :
    ordinaryHypergeometric a b c z = value m c (fun t =>
      (1 - z * t) ^ (l - a - b) *
        ordinaryHypergeometric (l - a) (l - b) m (z * t) *
        ordinaryHypergeometric (a + b - l) (l - m) (c - m)
          (z * (1 - t) / (1 - z * t))) := by
  exact ordinary_eq_value_of_regularized_product a b c m (l - a) (l - b) (a + b - l) (l - m)
    (l - a - b) hz hreg
    (regularizedGaussHypergeometric_eq_erdelyi_product_integral a b c m l hm hcm
      (mem_cutPlane_of_norm_lt_one (hz.trans (by norm_num)))).2

/-- Erdélyi's second product integral, Rao–Lakshminarayanan (8.8). -/
theorem erdelyi_second (a b c m a' : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hm : 0 < m.re) (hcm : 0 < (c - m).re)
    (hreg : LowerParametersRegular {c, m, c - m}) :
    ordinaryHypergeometric a b c z = value m c (fun t =>
      (1 - z * t) ^ (-a') * ordinaryHypergeometric (a - a') b m (z * t) *
        ordinaryHypergeometric a' (b - m) (c - m) (z * (1 - t) / (1 - z * t))) := by
  exact ordinary_eq_value_of_regularized_product a b c m (a - a') b a' (b - m) (-a') hz hreg
    (regularizedGaussHypergeometric_eq_erdelyi_second_product_integral a b c m a' hm hcm
      (mem_cutPlane_of_norm_lt_one (hz.trans (by norm_num)))).2

/-- Positive excess makes the unit-argument coefficient series absolutely summable, terminating
or not. -/
private theorem summable_norm_coeff {A B : Multiset ℂ} (h : A.card = B.card + 1)
    (hB : LowerParametersRegular B) (hex : 0 < (parameterExcess A B).re) :
    Summable fun n => ‖generalizedHypergeometricCoeff A B n‖ := by
  by_cases ha : IsTerminating A
  · exact (generalizedHypergeometricCoeff_summable_of_terminates ha).norm
  · have := (generalizedHypergeometric_unit_absolute_iff h hB ha (z := 1) (by simp)).mpr hex
    simpa [HypergeometricSeriesAbsolutelyConverges] using this

/-- The coefficient series converges absolutely in the open unit disk. -/
private theorem summable_norm_coeff_mul_pow {A B : Multiset ℂ}
    (h : A.card ≤ B.card + 1) (hB : LowerParametersRegular B) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => ‖generalizedHypergeometricCoeff A B n * w ^ n‖) :=
  (hasSum_generalizedHypergeometric_of_norm_lt_one h hB
    (z := ((‖w‖ : ℝ) : ℂ)) (by simpa using hw)).summable.norm.congr fun n => by
      simp [norm_pow]

/-- Rising factorials of nonnegative reals increase with the base. -/
private theorem norm_pochhammer_ofReal_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    ‖pochhammer (x : ℂ) k‖ ≤ ‖pochhammer (y : ℂ) k‖ := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, norm_mul, norm_mul,
      show (x : ℂ) + k = ((x + k : ℝ) : ℂ) by push_cast; ring,
      show (y : ℂ) + k = ((y + k : ℝ) : ℂ) by push_cast; ring, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by have := k.cast_nonneg (α := ℝ); linarith)]
    gcongr

/-- The Gauss function at unity is the sum of its coefficients (as a totalized sum). -/
private theorem ordinaryHypergeometric_one_eq_tsum (a b c : ℂ) :
    ordinaryHypergeometric a b c 1 = ∑' j, gaussHypergeometricCoeff a b c j := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [one_pow, smul_eq_mul, mul_one, ← ordinaryHypergeometricCoefficient_eq]

/-- A parameter with positive real part is not a nonpositive integer. -/
private theorem ne_neg_nat_of_re_pos {x : ℂ} (hx : 0 < x.re) : ∀ k : ℕ, x ≠ -(k : ℂ) :=
  fun k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `Γ(x + k) = (x)_k Γ(x)` away from the poles. -/
private theorem Gamma_add_nat_eq {x : ℂ} (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) (k : ℕ) :
    Gamma (x + k) = pochhammer x k * Gamma x := by
  rw [pochhammer, ← Gamma_add_nat_div_Gamma_eq x hx, div_mul_cancel₀ _ (Gamma_ne_zero hx)]

/-- The integrand of Erdélyi's `₃F₂` integral is a double series in `t^k (1-t)^j` on `(0, 1)`. -/
private theorem erdelyi_integrand_eq_tsum (a b c m l n : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (hln : LowerParametersRegular {l, n}) (hs : ∀ k : ℕ, c + m - l - n ≠ -(k : ℂ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
        generalizedHypergeometric {a, b, m} {l, n} (z * t) =
      ∑' p : ℕ × ℕ, generalizedHypergeometricCoeff {a, b, m} {l, n} p.1 * z ^ p.1 *
        gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) p.2 *
          ((t : ℂ) ^ p.1 * (1 - t : ℂ) ^ p.2) := by
  have hsreg : LowerParametersRegular {c + m - l - n} := fun x hx => by
    rw [Multiset.mem_singleton] at hx; rw [hx]; exact hs
  have h1t : ‖1 - (t : ℂ)‖ < 1 := by
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hzt : ‖z * (t : ℂ)‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg z]
  have hF := (hasFPowerSeriesOnBall_ordinaryHypergeometric (m - l) (c - l)
    (c + m - l - n)).hasSum_mul_pow (mem_eball_one_of_norm_lt_one h1t)
  have hGs := hasSum_generalizedHypergeometric_of_norm_lt_one (a := {a, b, m}) (by simp) hln hzt
  have hFn : Summable fun j => ‖gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) j *
      (1 - (t : ℂ)) ^ j‖ :=
    (summable_norm_coeff_mul_pow (A := {m - l, c - l}) (by simp) hsreg h1t).congr fun j => by
      simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton]
  have hGn := summable_norm_coeff_mul_pow (A := {a, b, m}) (by simp) hln hzt
  rw [← hF.tsum_eq, ← hGs.tsum_eq, mul_comm, tsum_mul_tsum_of_summable_norm hGn hFn]
  refine tsum_congr fun p => ?_
  rw [mul_pow]
  ring

/-- The beta moments of Erdélyi's double series, taken with real parts of the parameters, are
dominated by the product of the `₃F₂(z)` series and a `₃F₂(1)` series of excess `Re l`. -/
private theorem erdelyi_summable_majorant (a b c m l n : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (hl : 0 < l.re) (hn : 0 < n.re) (hex : 0 < (c + m - l - n).re)
    (hln : LowerParametersRegular {l, n}) (hs : ∀ k : ℕ, c + m - l - n ≠ -(k : ℂ)) :
    Summable fun p : ℕ × ℕ => ‖generalizedHypergeometricCoeff {a, b, m} {l, n} p.1 * z ^ p.1 *
        gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) p.2‖ *
      ‖pochhammer ((n.re : ℝ) : ℂ) p.1 *
          pochhammer ((((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)) p.2 /
        pochhammer (((c + m - l).re : ℝ) : ℂ) (p.1 + p.2)‖ := by
  have hNE : n.re ≤ (c + m - l).re := by
    have : (c + m - l).re = n.re + (c + m - l - n).re := by simp
    linarith
  have hEr : LowerParametersRegular {c + m - l - n, (((c + m - l).re : ℝ) : ℂ)} := fun x hx => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs
    · exact ne_neg_nat_of_re_pos (by simp only [ofReal_re]; linarith)
  have hexg : 0 < (parameterExcess {m - l, c - l, (((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)}
      {c + m - l - n, (((c + m - l).re : ℝ) : ℂ)}).re := by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, add_re, sub_re, ofReal_re]
    linarith
  have hprod := (summable_norm_coeff_mul_pow (A := {a, b, m}) (by simp) hln hz).mul_of_nonneg
    (summable_norm_coeff (by simp) hEr hexg) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hprod
  obtain ⟨k, j⟩ := p
  dsimp only
  have hle : ‖pochhammer ((n.re : ℝ) : ℂ) k /
      pochhammer ((((c + m - l).re : ℝ) : ℂ) + (j : ℂ)) k‖ ≤ 1 := by
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := norm_pochhammer_ofReal_le (x := n.re) (y := (c + m - l).re + j) hn.le
      (by have := j.cast_nonneg (α := ℝ); linarith) k
    push_cast at this
    exact this
  have hsplit : pochhammer ((n.re : ℝ) : ℂ) k *
      pochhammer ((((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)) j /
      pochhammer (((c + m - l).re : ℝ) : ℂ) (k + j) =
      pochhammer ((n.re : ℝ) : ℂ) k / pochhammer ((((c + m - l).re : ℝ) : ℂ) + (j : ℂ)) k *
        (pochhammer ((((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)) j /
          pochhammer (((c + m - l).re : ℝ) : ℂ) j) := by
    rw [add_comm k j, pochhammer_add]
    ring
  have hgj : generalizedHypergeometricCoeff {m - l, c - l,
      (((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)}
      {c + m - l - n, (((c + m - l).re : ℝ) : ℂ)} j =
      gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) j *
        (pochhammer ((((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)) j /
          pochhammer (((c + m - l).re : ℝ) : ℂ) j) := by
    simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    ring
  rw [hsplit, hgj]
  simp only [norm_mul]
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤
    ‖generalizedHypergeometricCoeff {a, b, m} {l, n} k‖ * ‖z ^ k‖ *
      ‖gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) j‖ *
      ‖pochhammer ((((c + m - l).re : ℝ) : ℂ) - ((n.re : ℝ) : ℂ)) j /
          pochhammer (((c + m - l).re : ℝ) : ℂ) j‖)
  nlinarith [this]

/-- Row `k` of the beta-transformed double series is a Gauss sum at unity, which returns the
Gauss coefficient of `z^k`. -/
private theorem erdelyi_hasSum_row (a b c m l n z : ℂ) (hm : 0 < m.re) (hl : 0 < l.re)
    (hn : 0 < n.re) (he : 0 < (c + m - l).re) (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hs : ∀ k : ℕ, c + m - l - n ≠ -(k : ℂ)) (k : ℕ) :
    HasSum (fun j => generalizedHypergeometricCoeff {a, b, m} {l, n} k * z ^ k *
        gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) j *
          (pochhammer n k * pochhammer (c + m - l - n) j / pochhammer (c + m - l) (k + j)))
      (gaussHypergeometricCoeff a b c k * z ^ k *
        (Gamma l * Gamma (c + m - l) / (Gamma c * Gamma m))) := by
  have hek : 0 < (c + m - l + k).re := by
    have : (c + m - l + k).re = (c + m - l).re + k := by simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hlk : 0 < (c + m - l + k - (m - l) - (c - l)).re := by
    rw [show c + m - l + k - (m - l) - (c - l) = l + k by ring]; simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hsum : Summable fun j => gaussHypergeometricCoeff (m - l) (c - l) (c + m - l + k) j := by
    refine Summable.of_norm ((summable_norm_coeff (A := {m - l, c - l})
      (B := {c + m - l + k}) (by simp) (fun x hx => ?_) ?_).congr fun j => ?_)
    · rw [Multiset.mem_singleton] at hx; rw [hx]; exact ne_neg_nat_of_re_pos hek
    · simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton]
      convert hlk using 2; ring
    · simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton]
  have hgs := gauss_summation (ne_neg_nat_of_re_pos hek) hlk
  rw [ordinaryHypergeometric_one_eq_tsum, show c + m - l + k - (m - l) - (c - l) = l + k by ring,
    show c + m - l + k - (m - l) = c + k by ring,
    show c + m - l + k - (c - l) = m + k by ring] at hgs
  have hrowv := (hsum.hasSum.mul_left (generalizedHypergeometricCoeff {a, b, m} {l, n} k *
    z ^ k * pochhammer n k / pochhammer (c + m - l) k))
  rw [hgs] at hrowv
  convert hrowv using 1
  · funext j
    have hsj : pochhammer (c + m - l - n) j ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hs j
    rw [pochhammer_add]
    simp only [gaussHypergeometricCoeff]
    generalize pochhammer (c + m - l - n) j = S at hsj ⊢
    field_simp
  · rw [Gamma_add_nat_eq (ne_neg_nat_of_re_pos he), Gamma_add_nat_eq (ne_neg_nat_of_re_pos hl),
      Gamma_add_nat_eq hc, Gamma_add_nat_eq (ne_neg_nat_of_re_pos hm)]
    have h1 := pochhammer_ne_zero_of_not_neg_nat (ne_neg_nat_of_re_pos hn) k
    have h2 := pochhammer_ne_zero_of_not_neg_nat (ne_neg_nat_of_re_pos he) k
    have h3 := pochhammer_ne_zero_of_not_neg_nat (ne_neg_nat_of_re_pos hl) k
    have h4 := pochhammer_ne_zero_of_not_neg_nat (ne_neg_nat_of_re_pos hm) k
    have h5 := pochhammer_ne_zero_of_not_neg_nat hc k
    have g1 := Gamma_ne_zero_of_re_pos he
    have g2 := Gamma_ne_zero_of_re_pos hl
    have g3 := Gamma_ne_zero hc
    have g4 := Gamma_ne_zero_of_re_pos hm
    simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    field_simp

/-- Erdélyi's `₃F₂` integral uses the weight `t^(n-1)`. The beta moments and Gauss
summation give the Gauss hypergeometric coefficients in the open unit disk.
Rao–Lakshminarayanan (8.9) prints `t^(m-1)` and a factor with an unbound exponent. -/
theorem erdelyi_threeF2 (a b c m l n : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (hm : 0 < m.re) (hl : 0 < l.re) (hn : 0 < n.re)
    (hex : 0 < (c + m - l - n).re)
    (hreg : LowerParametersRegular {c, l, n, c + m - l - n}) :
    ordinaryHypergeometric a b c z =
      Gamma c * Gamma m / (Gamma l * Gamma n * Gamma (c + m - l - n)) *
        ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) *
          (1 - t : ℂ) ^ (c + m - l - n - 1) *
          ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
          generalizedHypergeometric {a, b, m} {l, n} (z * t) := by
  have he : 0 < (c + m - l).re := by
    have : (c + m - l).re = n.re + (c + m - l - n).re := by simp
    rw [this]; linarith
  have hc : ∀ k : ℕ, c ≠ -(k : ℂ) := hreg c (by simp)
  have hs : ∀ k : ℕ, c + m - l - n ≠ -(k : ℂ) := hreg _ (by simp)
  have hln : LowerParametersRegular {l, n} := fun x hx => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ne_neg_nat_of_re_pos hl
    · exact ne_neg_nat_of_re_pos hn
  have g1 := Gamma_ne_zero_of_re_pos he
  have g2 := Gamma_ne_zero_of_re_pos hl
  have g3 := Gamma_ne_zero hc
  have g4 := Gamma_ne_zero_of_re_pos hm
  -- the right side as a normalized beta transform
  have hR : Gamma c * Gamma m / (Gamma l * Gamma n * Gamma (c + m - l - n)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) *
        (1 - t : ℂ) ^ (c + m - l - n - 1) *
        ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
        generalizedHypergeometric {a, b, m} {l, n} (z * t) =
      Gamma c * Gamma m / (Gamma l * Gamma (c + m - l)) * value n (c + m - l) (fun t =>
        ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
        generalizedHypergeometric {a, b, m} {l, n} (z * t)) := by
    have hint : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) *
        (1 - t : ℂ) ^ (c + m - l - n - 1) *
        ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
        generalizedHypergeometric {a, b, m} {l, n} (z * t)) =
        ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) * (1 - t : ℂ) ^ (c + m - l - n - 1) *
          (ordinaryHypergeometric (m - l) (c - l) (c + m - l - n) (1 - (t : ℂ)) *
          generalizedHypergeometric {a, b, m} {l, n} (z * t)) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [value_def, hint, ← mul_assoc]
    congr 1
    field_simp
  have h1 := hasSum_value_tsum hn hex (fun p : ℕ × ℕ =>
    generalizedHypergeometricCoeff {a, b, m} {l, n} p.1 * z ^ p.1 *
      gaussHypergeometricCoeff (m - l) (c - l) (c + m - l - n) p.2) (fun p => p.1) (fun p => p.2)
    (erdelyi_summable_majorant a b c m l n hz hl hn hex hln hs)
  have hfib := (h1.prod_fiberwise (erdelyi_hasSum_row a b c m l n z hm hl hn he hc hs)).mul_left
    (Gamma c * Gamma m / (Gamma l * Gamma (c + m - l)))
  have hL := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz)
  rw [hR, value_congr fun t ht => erdelyi_integrand_eq_tsum a b c m l n hz hln hs ht]
  refine hL.unique (hfib.congr_fun fun k => ?_)
  field_simp

end DLMF.Hypergeometric.BetaTransform
