/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.KummerM
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Confluent.Confluence
import DLMF.Confluent.KummerProperties
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Normed.Group.Tannery
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Locally uniform confluence limits

Kristensson, *Second Order Differential Equations*, Chapter 7, (7.1), pp. 123–125,
and (7.10)–(7.11), pp. 132–133. Limits are locally uniform in the complex argument.
The limiting `₀F₁` is used directly as Mathlib's regularized series times `Γ(c)`.
-/

public noncomputable section

open Complex Filter Set DLMF.Hypergeometric
open scoped Topology

namespace DLMF.Confluent

/-- A summable Gauss majorant on each bounded disk gives locally uniform confluence. -/
private theorem tendstoLocallyUniformly_ordinaryHypergeometric_div_of_coeff
    (a b : ℝ → ℂ) (c : ℂ) (d : ℕ → ℂ)
    (hlim : ∀ n, Tendsto
      (fun t => gaussHypergeometricCoeff (a t) (b t) c n / (t : ℂ) ^ n) atTop (𝓝 (d n)))
    (hbound : ∀ R : ℝ, 0 < R → ∃ T : ℝ, R < T ∧ ∃ A B : ℂ,
      ∀ᶠ t in atTop, ∀ n, ‖gaussHypergeometricCoeff (a t) (b t) c n / (t : ℂ) ^ n‖ ≤
        ‖gaussHypergeometricCoeff A B c n / (T : ℂ) ^ n‖) :
    TendstoLocallyUniformly (fun t : ℝ => fun z : ℂ => ₂F₁ (a t) (b t) c (z / t))
      (fun z : ℂ => ∑' n, d n * z ^ n) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨T, hRT, A, B, hab⟩ := hbound R hR
  have hT := hR.trans hRT
  let G (n : ℕ) := ‖gaussHypergeometricCoeff A B c n / (T : ℂ) ^ n‖ * R ^ n
  have harg : ‖(R : ℂ) / (T : ℂ)‖ < 1 := by
    rwa [norm_div, norm_real, norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hT.le,
      div_lt_one hT]
  have hG : Summable G := by
    have h := summable_norm_gaussHypergeometricCoeff_mul_pow A B c harg
    simpa only [G, norm_div, norm_mul, div_pow, norm_pow, norm_real,
      Real.norm_of_nonneg hR.le, div_mul_eq_mul_div, mul_div_assoc] using h
  have hcoeff (n : ℕ) : ‖d n‖ ≤ ‖gaussHypergeometricCoeff A B c n / (T : ℂ) ^ n‖ :=
    le_of_tendsto (hlim n).norm (hab.mono fun t ht => ht n)
  have hfirst : Tendsto (fun p : ℝ × ℂ => p.1) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
  have hsecond : Tendsto (fun p : ℝ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hnear : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 z, ‖p.2‖ ≤ R := by
    have := (continuous_norm.tendsto z).eventually
      (Iio_mem_nhds (show ‖z‖ < R by dsimp [R]; linarith))
    exact hsecond.eventually (this.mono fun _ hx => hx.le)
  have hfixed : Tendsto (fun p : ℝ × ℂ => ∑' n, d n * p.2 ^ n)
      (atTop ×ˢ 𝓝 z) (𝓝 (∑' n, d n * z ^ n)) := by
    apply tendsto_tsum_of_dominated_convergence hG
    · intro n
      exact (hsecond.pow n).const_mul (d n)
    · filter_upwards [hnear] with p hp n
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hcoeff n) (pow_le_pow_left₀ (norm_nonneg _) hp n)
        (by positivity) (norm_nonneg _)
  have hfam : Tendsto (fun p : ℝ × ℂ => ₂F₁ (a p.1) (b p.1) c (p.2 / p.1))
      (atTop ×ˢ 𝓝 z) (𝓝 (∑' n, d n * z ^ n)) := by
    have he (p : ℝ × ℂ) :
        ₂F₁ (a p.1) (b p.1) c (p.2 / p.1) =
          ∑' n : ℕ, (gaussHypergeometricCoeff (a p.1) (b p.1) c n / (p.1 : ℂ) ^ n) *
            p.2 ^ n := by
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_congr fun n => ?_
      simp only [gaussHypergeometricCoeff, pochhammer, smul_eq_mul, div_pow]
      ring
    simp_rw [he]
    apply tendsto_tsum_of_dominated_convergence hG
    · intro n
      exact ((hlim n).comp hfirst).mul (hsecond.pow n)
    · filter_upwards [hnear, hfirst.eventually hab] with p hp ht n
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ht n) (pow_le_pow_left₀ (norm_nonneg _) hp n)
        (by positivity) (norm_nonneg _)
  exact (hfixed.prodMk_nhds hfam).mono_right (nhds_le_uniformity _)

/-- Separating two scale factors in a Gauss coefficient. -/
private lemma gaussHypergeometricCoeff_div_mul_pow (a b c u v : ℂ) (n : ℕ) :
    gaussHypergeometricCoeff a b c n / (u * v) ^ n =
      (pochhammer a n / u ^ n) * (pochhammer b n / v ^ n) /
        (pochhammer c n * n.factorial) := by
  simp only [gaussHypergeometricCoeff, mul_pow]
  ring

/-- A normalized Pochhammer symbol with linear argument is bounded by its value at the
smallest scale with a nonnegative real argument. -/
private theorem norm_pochhammer_mul_div_pow_le (k : ℂ) {S s : ℝ}
    (hS : 0 < S) (hs : S ≤ s) (n : ℕ) :
    ‖pochhammer (k * s) n / (s : ℂ) ^ n‖ ≤
      ‖pochhammer (↑(‖k‖ * S)) n / (S : ℂ) ^ n‖ := by
  have hs₀ := hS.trans_le hs
  have hrec (u : ℂ) (v : ℝ) (hv : 0 < v) (n : ℕ) :
      pochhammer (u * v) (n + 1) / (v : ℂ) ^ (n + 1) =
        (pochhammer (u * v) n / (v : ℂ) ^ n) * (u + (n : ℂ) / v) := by
    rw [pochhammer_succ, pow_succ]
    field_simp [ofReal_ne_zero.mpr hv.ne']
  rw [ofReal_mul]
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [hrec _ _ hs₀, hrec _ _ hS, norm_mul, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
    calc
      ‖k + (n : ℂ) / s‖ ≤ ‖k‖ + (n : ℝ) / s := by
        simpa only [norm_div, norm_natCast, norm_real, Real.norm_of_nonneg hs₀.le] using
          norm_add_le k ((n : ℂ) / s)
      _ ≤ ‖k‖ + (n : ℝ) / S := by gcongr
      _ = ‖(‖k‖ : ℂ) + (n : ℂ) / S‖ := by
        rw [← ofReal_natCast, ← ofReal_div, ← ofReal_add, norm_real,
          Real.norm_of_nonneg (by positivity)]

/-- A normalized Pochhammer symbol with linear argument tends to its leading coefficient. -/
private theorem tendsto_pochhammer_mul_div_pow (k : ℂ) (n : ℕ) :
    Tendsto (fun s : ℝ => pochhammer (k * s) n / (s : ℂ) ^ n) atTop (𝓝 (k ^ n)) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have hi : Tendsto (fun s : ℝ => (s : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
        (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hh : Tendsto (fun s : ℝ => k + (n : ℂ) / s) atTop (𝓝 k) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using (hi.const_mul (n : ℂ)).const_add k
    rw [pow_succ]
    apply (ih.mul hh).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [pochhammer_succ, pow_succ]
    field_simp [ofReal_ne_zero.mpr hs.ne']

/-- Kristensson, Chapter 7, (7.1), pp. 123–125: Gauss-to-Kummer confluence,
locally uniformly in the argument. A fixed complex shift of the large upper parameter
is allowed, as in the existing pointwise confluence theorem. -/
theorem tendstoLocallyUniformly_ordinaryHypergeometric_add_div_atTop
    (a c d : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    TendstoLocallyUniformly
      (fun t : ℝ => fun z : ℂ => ordinaryHypergeometric a (d + t) c (z / t))
      (kummerM a c) atTop := by
  let d₀ : ℕ → ℂ := kummerMCoeff a c
  have he (A B : ℂ) (t : ℝ) (n : ℕ) :
      gaussHypergeometricCoeff A B c n / (t : ℂ) ^ n =
        kummerMCoeff A c n * (pochhammer B n / (t : ℂ) ^ n) := by
    simp only [gaussHypergeometricCoeff, kummerMCoeff]
    ring
  have hlim (n : ℕ) : Tendsto
      (fun t : ℝ => gaussHypergeometricCoeff a (d + t) c n / (t : ℂ) ^ n)
      atTop (𝓝 (d₀ n)) := by
    simpa only [he, d₀, mul_one] using
      (tendsto_pochhammer_add_div_pow d n).const_mul (kummerMCoeff a c n)
  have h := tendstoLocallyUniformly_ordinaryHypergeometric_div_of_coeff
    (fun _ => a) (fun t => d + t) c d₀ hlim (by
      intro R hR
      refine ⟨R + 1, by linarith, a, ((R + 1 + ‖d‖ : ℝ) : ℂ), ?_⟩
      filter_upwards [eventually_ge_atTop (R + 1)] with t ht n
      simp only [he, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_pochhammer_add_div_pow_le d (by linarith) ht n)
        (norm_nonneg _))
  convert h using 1
  funext z
  exact ((hasFPowerSeriesOnBall_kummerM hc).hasSum_mul_pow (by simp)).tsum_eq.symm

/-- Kristensson, Chapter 7, (7.10), pp. 132–133: sending both upper parameters
to infinity at square-root rate gives `₀F₁` with argument `k₁ k₂ z`.
The assertion includes zero values of either scale factor. -/
theorem tendstoLocallyUniformly_ordinaryHypergeometric_sqrt_div_atTop
    (k₁ k₂ c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    TendstoLocallyUniformly
      (fun t : ℝ => fun z : ℂ => ordinaryHypergeometric
        (k₁ * Real.sqrt t) (k₂ * Real.sqrt t) c (z / t))
      (fun z => Gamma c * regularizedHGFun (∅ : Multiset ℂ) {c} (k₁ * k₂ * z))
      atTop := by
  let d : ℕ → ℂ := fun n => (k₁ * k₂) ^ n / (pochhammer c n * n.factorial)
  have he (k l : ℂ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
      gaussHypergeometricCoeff (k * Real.sqrt t) (l * Real.sqrt t) c n / (t : ℂ) ^ n =
        (pochhammer (k * Real.sqrt t) n / (Real.sqrt t : ℂ) ^ n) *
          (pochhammer (l * Real.sqrt t) n / (Real.sqrt t : ℂ) ^ n) /
            (pochhammer c n * n.factorial) := by
    have heq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt ht]
    rw [← heq, gaussHypergeometricCoeff_div_mul_pow]
  have hlim (n : ℕ) : Tendsto
      (fun t : ℝ => gaussHypergeometricCoeff (k₁ * Real.sqrt t)
        (k₂ * Real.sqrt t) c n / (t : ℂ) ^ n) atTop (𝓝 (d n)) := by
    rw [show d n = (k₁ ^ n * k₂ ^ n) / (pochhammer c n * n.factorial) by simp [d, mul_pow]]
    apply ((((tendsto_pochhammer_mul_div_pow k₁ n).comp Real.tendsto_sqrt_atTop).mul
      ((tendsto_pochhammer_mul_div_pow k₂ n).comp Real.tendsto_sqrt_atTop)).div_const _).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (he k₁ k₂ ht n).symm
  have h0 := tendstoLocallyUniformly_ordinaryHypergeometric_div_of_coeff
    (fun t => k₁ * Real.sqrt t) (fun t => k₂ * Real.sqrt t) c d hlim (by
      intro R hR
      let T : ℝ := R + 1
      have hT : 0 < T := by dsimp [T]; linarith
      refine ⟨T, by dsimp [T]; linarith, (‖k₁‖ : ℂ) * Real.sqrt T,
        (‖k₂‖ : ℂ) * Real.sqrt T, ?_⟩
      filter_upwards [eventually_ge_atTop T] with t ht n
      rw [he k₁ k₂ (hT.le.trans ht), he _ _ hT.le]
      have h₁ := norm_pochhammer_mul_div_pow_le k₁
        (Real.sqrt_pos.2 hT) (Real.sqrt_le_sqrt ht) n
      have h₂ := norm_pochhammer_mul_div_pow_le k₂
        (Real.sqrt_pos.2 hT) (Real.sqrt_le_sqrt ht) n
      simp only [norm_div, norm_mul, ofReal_mul] at h₁ h₂ ⊢
      exact div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (by positivity))
  convert h0 using 1
  funext z
  rw [regularizedHGFun_eq_tsum, ← tsum_mul_left]
  apply tsum_congr fun n => ?_
  have hGc := Gamma_ne_zero hc
  have hp : pochhammer c n = Gamma (c + n) / Gamma c :=
    (Gamma_add_nat_div_Gamma_eq (n := n) c hc).symm
  have hGcn := Gamma_ne_zero (not_neg_nat_add_nat hc n)
  have h0F1 : regularizedHGFunCoeff (∅ : Multiset ℂ) {c} n =
      1 / (n.factorial * Gamma (c + n)) := by simp [regularizedHGFunCoeff]
  dsimp only [d]
  rw [h0F1, hp, mul_pow]
  field_simp [hGc, hGcn, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

end DLMF.Confluent
