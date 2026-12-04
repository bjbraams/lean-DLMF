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

/-!
# Beta transforms of finite hypergeometric expressions

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 8,
(8.7)–(8.14). The coefficient formula evaluates each finite transformed expression
explicitly, including polynomial prefactors and powers of `1-t`.

## Main results

* `value_def`: The defining normalized integral of RL-8.06
* `value_monomial_mul_one_sub`: Beta moments of two monomials, Rao–Lakshminarayanan (8.11)–(8.13),
  RL-8.06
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

/-- The defining normalized integral of RL-8.06. -/
theorem value_def (d e : ℂ) (f : ℝ → ℂ) :
    value d e f = Gamma e / (Gamma d * Gamma (e - d)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * f t := rfl

/-- Beta moments of two monomials, Rao–Lakshminarayanan (8.11)–(8.13), RL-8.06. -/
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
  sorry

end DLMF.Hypergeometric.BetaTransform
