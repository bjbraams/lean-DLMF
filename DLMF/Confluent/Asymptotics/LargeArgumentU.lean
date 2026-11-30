/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Asymptotics
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.RingTheory.Binomial
import DLMF.Confluent.Continuation
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.Recurrence.Contiguous
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Large-argument expansion of Tricomi's function (DLMF §13.7)

The coefficients and asymptotic expansion of `U(a, b, z)` for large `z`.

## Main definitions

* `tricomiCoeff`, `kummerCoeff`: the coefficients of the expansions 13.7.3 and 13.7.1.

## Main results

* `hasAsymptoticExpansion_kummerU`: `U(a,b,x) ~ ∑ (-1)^s (a)_s (a-b+1)_s / s! · x^{-a-s}` on the
  positive axis for all complex `a, b`, from the Laplace integral for `re a > 0` and the
  contiguous relation 13.3.10.
* `hasAsymptoticExpansion_kummerU_sector`: the same expansion for complex `z → ∞` in every
  sector `δ |z| ≤ re z`, from Watson's lemma in a sector.

-/

public section

open Complex Filter MeasureTheory Asymptotics

open scoped Real Topology Nat

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- The coefficient `(-1)^s (a)_s (a-b+1)_s / s!` of the Tricomi expansion. -/
@[expose]
def tricomiCoeff (a b : ℂ) (s : ℕ) : ℂ :=
  (-1) ^ s * pochhammer a s * pochhammer (a - b + 1) s / s.factorial

/-- Binomial coefficients with negated upper index as Pochhammer symbols. -/
theorem ring_choose_neg_eq_pochhammer (r : ℂ) (n : ℕ) :
    Ring.choose (-r) n = (-1) ^ n * pochhammer r n / n.factorial := by
  rw [Ring.choose_neg', Int.negOnePow_def, zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, zsmul_eq_mul]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hf, pochhammer, ← h]
  push_cast
  ring

/-- The binomial expansion of `(1+t)^β` at `t = 0⁺`, with an `O(t^N)` remainder. -/
theorem one_add_cpow_sub_sum_isBigO (β : ℂ) (N : ℕ) :
    (fun t : ℝ => (1 + (t : ℂ)) ^ β - ∑ n ∈ Finset.range N, Ring.choose β n * (t : ℂ) ^ n)
      =O[𝓝[>] 0] fun t => t ^ N := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := β)).isBigO_sub_partialSum_pow N
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ((h.comp_tendsto ht).congr' (Eventually.of_forall fun t => ?_) ?_)
  · simp [FormalMultilinearSeries.partialSum, binomialSeries,
      smul_eq_mul, mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [abs_of_pos (show (0 : ℝ) < t from ht)]

/-- **Tricomi's expansion for `re a > 0`**, by Watson's lemma applied to the Laplace
representation 13.4.4. -/
theorem hasAsymptoticExpansion_kummerU_of_re_pos {a b : ℂ} (ha : 0 < a.re) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun x : ℝ => kummerU a b x) := by
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) with hFdef
  have hint : IntegrableOn (fun t => Real.exp (-1 * t) • F t) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (kummerU_laplace_integrable (b := b) ha
      (z := 1) (by simp)) (fun t _ => ?_) measurableSet_Ioi
    simp only [hFdef, Complex.real_smul, Complex.ofReal_exp]
    push_cast
    ring
  have hF : ∀ N : ℕ, (fun t => F t - ∑ n ∈ Finset.range N,
      ((t : ℂ) ^ ((n : ℂ) + a - 1)) • Ring.choose (b - a - 1) n) =O[𝓝[>] 0]
      fun t => t ^ ((N : ℝ) + a.re - 1) := by
    intro N
    have h1 : (fun t : ℝ => (t : ℂ) ^ (a - 1)) =O[𝓝[>] 0] fun t => t ^ (a.re - 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [norm_cpow_eq_rpow_re_of_pos ht, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      simp
    refine ((h1.mul (one_add_cpow_sub_sum_isBigO (b - a - 1) N)).congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      simp only [hFdef, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n : ℂ) + a - 1 = (n : ℂ) + (a - 1) by ring, Complex.cpow_add _ _ ht0,
        Complex.cpow_natCast]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [show (N : ℝ) + a.re - 1 = (a.re - 1) + N by ring, Real.rpow_add ht,
        Real.rpow_natCast]
  have hW := (hasAsymptoticExpansion_integral_exp_smul_cpow ha hint hF).const_smul
    (1 / Gamma a)
  have ha' : ∀ k : ℕ, a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (hW.congr' ?_).congr_coeff (congrFun ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [kummerU_laplace ha (by simpa using hx)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hFdef, Complex.real_smul, Complex.ofReal_exp]
    push_cast
    ring
  · funext n
    have hG : Gamma (a + n) / Gamma a = pochhammer a n := Gamma_add_nat_div_Gamma_eq (n := n) a ha'
    have hG0 : Gamma a ≠ 0 := Complex.Gamma_ne_zero ha'
    simp only [Pi.smul_apply, smul_eq_mul, tricomiCoeff]
    rw [show b - a - 1 = -(a - b + 1) by ring, ring_choose_neg_eq_pochhammer,
      show (n : ℂ) + a = a + n by ring, ← hG]
    field_simp

/-- The coefficient recurrence behind 13.3.10. -/
theorem tricomiCoeff_sub_one_succ (a b : ℂ) (n : ℕ) :
    tricomiCoeff (a - 1) b (n + 1) =
      tricomiCoeff a (b + 1) (n + 1) - (b - a) * tricomiCoeff a b n := by
  simp only [tricomiCoeff]
  have h1 : pochhammer (a - 1) (n + 1) = (a - 1) * pochhammer a n := by
    rw [pochhammer_succ_left, sub_add_cancel]
  have h2 : pochhammer (a - 1 - b + 1) (n + 1) = (a - b) * pochhammer (a - b + 1) n := by
    rw [pochhammer_succ_left]; ring_nf
  have h3 : pochhammer (a - (b + 1) + 1) (n + 1) = (a - b) * pochhammer (a - b + 1) n := by
    rw [pochhammer_succ_left]; ring_nf
  rw [h1, h2, h3, pochhammer_succ, Nat.factorial_succ]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp
  ring

/-- The leading coefficient of the Tricomi expansion is `1`. -/
theorem tricomiCoeff_zero (a b : ℂ) : tricomiCoeff a b 0 = 1 := by
  simp [tricomiCoeff, pochhammer_zero]

/-- The norm of the Tricomi scale on the positive axis. -/
theorem norm_ofReal_cpow_neg_add {x : ℝ} (hx : 0 < x) (n : ℕ) (a : ℂ) :
    ‖(x : ℂ) ^ (-((n : ℂ) + a))‖ = x ^ (-((n : ℝ) + a.re)) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- The downward step in the first parameter, from DLMF 13.3.10:
`U(a-1,b,x) = x U(a,b+1,x) - (b-a) U(a,b,x)`. -/
theorem hasAsymptoticExpansion_kummerU_sub_one {a b : ℂ}
    (h1 : HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + a)))
      (tricomiCoeff a (b + 1)) (fun x : ℝ => kummerU a (b + 1) x))
    (h2 : HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun x : ℝ => kummerU a b x)) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + (a - 1))))
      (tricomiCoeff (a - 1) b) (fun x : ℝ => kummerU (a - 1) b x) := by
  intro N
  have hx1 : (fun x : ℝ => (x : ℂ) * ((x : ℂ) ^ (-((N : ℂ) + a)))) =ᶠ[atTop]
      fun x : ℝ => (x : ℂ) ^ (-((N : ℂ) + (a - 1))) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [show -((N : ℂ) + (a - 1)) = 1 + -((N : ℂ) + a) by ring, Complex.cpow_add _ _ hx0,
      Complex.cpow_one]
  have hA : (fun x : ℝ => (x : ℂ) * (kummerU a (b + 1) x -
      ∑ n ∈ Finset.range N, (x : ℂ) ^ (-((n : ℂ) + a)) • tricomiCoeff a (b + 1) n)) =O[atTop]
      fun x : ℝ => (x : ℂ) ^ (-((N : ℂ) + (a - 1))) :=
    ((isBigO_refl (fun x : ℝ => (x : ℂ)) atTop).mul (h1 N)).congr' EventuallyEq.rfl hx1
  have hφ : (fun x : ℝ => (x : ℂ) ^ (-(((N - 1 : ℕ) : ℂ) + a))) =O[atTop]
      fun x : ℝ => (x : ℂ) ^ (-((N : ℂ) + (a - 1))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    rw [norm_ofReal_cpow_neg_add hx0, one_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.sub_re,
      Complex.one_re]
    have : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ N - 1 + 1)
    linarith
  have hB := (((h2 (N - 1)).trans hφ).const_mul_left (b - a))
  refine (hA.sub hB).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hU := kummerU_contiguous_shift_a a b x hx0
  have hsh : ∀ n : ℕ, (x : ℂ) ^ (-((n : ℂ) + a)) =
      (x : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + (a - 1))) := fun n => by push_cast; ring_nf
  have hmul : ∀ n : ℕ, (x : ℂ) * (x : ℂ) ^ (-((n : ℂ) + a)) =
      (x : ℂ) ^ (-((n : ℂ) + (a - 1))) := fun n => by
    rw [show -((n : ℂ) + (a - 1)) = 1 + -((n : ℂ) + a) by ring, Complex.cpow_add _ _ hx0,
      Complex.cpow_one]
  simp only [smul_eq_mul]
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    linear_combination -hU
  · have hsum : ∑ n ∈ Finset.range (M + 1), (x : ℂ) ^ (-((n : ℂ) + (a - 1))) *
        tricomiCoeff (a - 1) b n =
        (x : ℂ) * ∑ n ∈ Finset.range (M + 1), (x : ℂ) ^ (-((n : ℂ) + a)) *
          tricomiCoeff a (b + 1) n -
        (b - a) * ∑ n ∈ Finset.range M, (x : ℂ) ^ (-((n : ℂ) + a)) * tricomiCoeff a b n := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum, mul_add,
        Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range M,
          (x : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) + (a - 1))) * tricomiCoeff (a - 1) b (i + 1) =
          (x : ℂ) * ((x : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) + a)) * tricomiCoeff a (b + 1) (i + 1)) -
            (b - a) * ((x : ℂ) ^ (-((i : ℂ) + a)) * tricomiCoeff a b i) := by
        intro i _
        rw [tricomiCoeff_sub_one_succ, hsh i, ← hmul (i + 1)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hmul 0]
      simp only [tricomiCoeff_zero, Nat.cast_zero]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsum]
    linear_combination -hU

/-- **Tricomi's asymptotic expansion** (DLMF 13.7.3, Temme §7.2) on the positive axis:
`U(a,b,x) ~ ∑ (-1)^s (a)_s (a-b+1)_s / s! · x^{-a-s}` as `x → +∞`, for all complex `a, b`. -/
theorem hasAsymptoticExpansion_kummerU (a b : ℂ) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun x : ℝ => kummerU a b x) := by
  suffices h : ∀ m : ℕ, ∀ a b : ℂ, 0 < (a + m).re →
      HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + a)))
        (tricomiCoeff a b) (fun x : ℝ => kummerU a b x) by
    obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
    exact h m a b (by simp; linarith)
  intro m
  induction m with
  | zero => intro a b ha; exact hasAsymptoticExpansion_kummerU_of_re_pos (by simpa using ha)
  | succ m ih =>
    intro a b ha
    have h := hasAsymptoticExpansion_kummerU_sub_one
      (ih (a + 1) (b + 1) (by simp at ha ⊢; linarith))
      (ih (a + 1) b (by simp at ha ⊢; linarith))
    simpa using h

/-- The downward step in `a` along any filter on which `|z| ≥ 1` eventually. -/
theorem hasAsymptoticExpansion_kummerU_sub_one_of_filter {l : Filter ℂ}
    (hl : ∀ᶠ z in l, 1 ≤ ‖z‖) {a b : ℂ}
    (h1 : HasAsymptoticExpansion l (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + a)))
      (tricomiCoeff a (b + 1)) (fun z => kummerU a (b + 1) z))
    (h2 : HasAsymptoticExpansion l (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun z => kummerU a b z)) :
    HasAsymptoticExpansion l (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + (a - 1))))
      (tricomiCoeff (a - 1) b) (fun z => kummerU (a - 1) b z) := by
  intro N
  have hz0 : ∀ᶠ z in l, z ≠ 0 := hl.mono fun z hz h => by rw [h, norm_zero] at hz; linarith
  have hmul : ∀ z : ℂ, z ≠ 0 → ∀ w : ℂ, z * z ^ (-(w + a)) = z ^ (-(w + (a - 1))) := by
    intro z hz w
    rw [show -(w + (a - 1)) = 1 + -(w + a) by ring, Complex.cpow_add _ _ hz, Complex.cpow_one]
  have hA : (fun z : ℂ => z * (kummerU a (b + 1) z -
      ∑ n ∈ Finset.range N, z ^ (-((n : ℂ) + a)) • tricomiCoeff a (b + 1) n)) =O[l]
      fun z : ℂ => z ^ (-((N : ℂ) + (a - 1))) :=
    ((isBigO_refl (fun z : ℂ => z) l).mul (h1 N)).congr' EventuallyEq.rfl
      (hz0.mono fun z hz => hmul z hz _)
  have hφ : (fun z : ℂ => z ^ (-(((N - 1 : ℕ) : ℂ) + a))) =O[l]
      fun z : ℂ => z ^ (-((N : ℂ) + (a - 1))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hl] with z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.zero_sub, CharP.cast_eq_zero, zero_add, one_mul]
      rw [show -(a - 1) = 1 + -a by ring, Complex.cpow_add _ _ hz0, Complex.cpow_one, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hz
    · rw [one_mul, show ((N - 1 : ℕ) : ℂ) + a = (N : ℂ) + (a - 1) by
        rw [Nat.cast_sub hN]; push_cast; ring]
  have hB := (((h2 (N - 1)).trans hφ).const_mul_left (b - a))
  refine (hA.sub hB).congr' ?_ EventuallyEq.rfl
  filter_upwards [hz0] with x hx0
  have hU := kummerU_contiguous_shift_a a b x hx0
  have hsh : ∀ n : ℕ, x ^ (-((n : ℂ) + a)) = x ^ (-(((n + 1 : ℕ) : ℂ) + (a - 1))) :=
    fun n => by push_cast; ring_nf
  simp only [smul_eq_mul]
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    linear_combination -hU
  · have hsum : ∑ n ∈ Finset.range (M + 1), x ^ (-((n : ℂ) + (a - 1))) *
        tricomiCoeff (a - 1) b n =
        x * ∑ n ∈ Finset.range (M + 1), x ^ (-((n : ℂ) + a)) * tricomiCoeff a (b + 1) n -
        (b - a) * ∑ n ∈ Finset.range M, x ^ (-((n : ℂ) + a)) * tricomiCoeff a b n := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum, mul_add,
        Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range M,
          x ^ (-(((i + 1 : ℕ) : ℂ) + (a - 1))) * tricomiCoeff (a - 1) b (i + 1) =
          x * (x ^ (-(((i + 1 : ℕ) : ℂ) + a)) * tricomiCoeff a (b + 1) (i + 1)) -
            (b - a) * (x ^ (-((i : ℂ) + a)) * tricomiCoeff a b i) := by
        intro i _
        rw [tricomiCoeff_sub_one_succ, hsh i, ← hmul x hx0 ((i + 1 : ℕ) : ℂ)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hmul x hx0 ((0 : ℕ) : ℂ)]
      simp only [tricomiCoeff_zero, Nat.cast_zero]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsum]
    linear_combination -hU

/-- Eventually along a sector filter at infinity, `1 ≤ |z|`. -/
theorem one_le_norm_sectorAtTop (δ : ℝ) : ∀ᶠ z in sectorAtTop δ, 1 ≤ ‖z‖ :=
  eventually_sectorAtTop (R := 1) fun _ hz _ => hz

/-- **Tricomi's expansion in a sector**, for `re a > 0`: as `z → ∞` with `δ |z| ≤ re z`,
`U(a,b,z) ~ ∑ (-1)^s (a)_s (a-b+1)_s / s! · z^{-a-s}` (DLMF 13.7.3). -/
theorem hasAsymptoticExpansion_kummerU_sector_of_re_pos {a b : ℂ} (ha : 0 < a.re) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ) (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun z => kummerU a b z) := by
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) with hFdef
  have hint : IntegrableOn (fun t => Real.exp (-1 * t) • F t) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (kummerU_laplace_integrable (b := b) ha
      (z := 1) (by simp)) (fun t _ => ?_) measurableSet_Ioi
    simp only [hFdef, Complex.real_smul, Complex.ofReal_exp]
    push_cast
    ring
  have hF : ∀ N : ℕ, (fun t => F t - ∑ n ∈ Finset.range N,
      ((t : ℂ) ^ ((n : ℂ) + a - 1)) • Ring.choose (b - a - 1) n) =O[𝓝[>] 0]
      fun t => t ^ ((N : ℝ) + a.re - 1) := by
    intro N
    have h1 : (fun t : ℝ => (t : ℂ) ^ (a - 1)) =O[𝓝[>] 0] fun t => t ^ (a.re - 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [norm_cpow_eq_rpow_re_of_pos ht, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      simp
    refine ((h1.mul (one_add_cpow_sub_sum_isBigO (b - a - 1) N)).congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      simp only [hFdef, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n : ℂ) + a - 1 = (n : ℂ) + (a - 1) by ring, Complex.cpow_add _ _ ht0,
        Complex.cpow_natCast]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [show (N : ℝ) + a.re - 1 = (a.re - 1) + N by ring, Real.rpow_add ht,
        Real.rpow_natCast]
  have hW := (hasAsymptoticExpansion_integral_cexp_smul_sector ha hδ hint hF).const_smul
    (1 / Gamma a)
  have ha' : ∀ k : ℕ, a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (hW.congr' ?_).congr_coeff (congrFun ?_)
  · refine eventually_sectorAtTop (R := 1) fun z hz hzs => ?_
    have hre : 0 < z.re := lt_of_lt_of_le (by positivity) hzs
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [kummerU_laplace ha hre]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hFdef]
    ring_nf
  · funext n
    have hG : Gamma (a + n) / Gamma a = pochhammer a n := Gamma_add_nat_div_Gamma_eq (n := n) a ha'
    have hG0 : Gamma a ≠ 0 := Complex.Gamma_ne_zero ha'
    simp only [Pi.smul_apply, smul_eq_mul, tricomiCoeff]
    rw [show b - a - 1 = -(a - b + 1) by ring, ring_choose_neg_eq_pochhammer,
      show (n : ℂ) + a = a + n by ring, ← hG]
    field_simp

/-- **Tricomi's expansion in a sector** (DLMF 13.7.3, Temme §7.2): for all complex `a, b`, as
`z → ∞` with `δ |z| ≤ re z` (`δ > 0`), `U(a,b,z) ~ ∑ (-1)^s (a)_s (a-b+1)_s / s! · z^{-a-s}`. -/
theorem hasAsymptoticExpansion_kummerU_sector (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ) (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + a)))
      (tricomiCoeff a b) (fun z => kummerU a b z) := by
  suffices h : ∀ m : ℕ, ∀ a b : ℂ, 0 < (a + m).re →
      HasAsymptoticExpansion (sectorAtTop δ) (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + a)))
        (tricomiCoeff a b) (fun z => kummerU a b z) by
    obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
    exact h m a b (by simp; linarith)
  intro m
  induction m with
  | zero =>
    intro a b ha
    exact hasAsymptoticExpansion_kummerU_sector_of_re_pos (by simpa using ha) hδ
  | succ m ih =>
    intro a b ha
    have h := hasAsymptoticExpansion_kummerU_sub_one_of_filter (one_le_norm_sectorAtTop δ)
      (ih (a + 1) (b + 1) (by simp at ha ⊢; linarith))
      (ih (a + 1) b (by simp at ha ⊢; linarith))
    simpa using h

/-- The partial sums of Tricomi's expansion in the form of DLMF 13.7.3. -/
theorem kummerU_sum_eq {x : ℝ} (hx : 0 < x) (a b : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range n, (x : ℂ) ^ (-((s : ℂ) + a)) • tricomiCoeff a b s =
      (x : ℂ) ^ (-a) * ∑ s ∈ Finset.range n,
        pochhammer a s * pochhammer (a - b + 1) s / s.factorial * (-(x : ℂ)) ^ (-(s : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, tricomiCoeff, Complex.cpow_neg (-(x : ℂ)), Complex.cpow_natCast,
    show -((s : ℂ) + a) = -a + -(s : ℂ) by ring, Complex.cpow_add _ _ hx0,
    Complex.cpow_neg _ (s : ℂ), Complex.cpow_natCast, neg_pow (x : ℂ) s, mul_inv]
  have h1 : ((-1 : ℂ) ^ s)⁻¹ = (-1) ^ s := by rw [← inv_pow, inv_neg, inv_one]
  rw [h1]
  ring

/-- The binomial expansion of `(1-t)^β` at `t = 0⁺`, with an `O(t^N)` remainder. -/
theorem one_sub_cpow_sub_sum_isBigO (β : ℂ) (N : ℕ) :
    (fun t : ℝ => (1 - (t : ℂ)) ^ β -
      ∑ n ∈ Finset.range N, Ring.choose β n * (-(t : ℂ)) ^ n) =O[𝓝[>] 0] fun t => t ^ N := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := β)).isBigO_sub_partialSum_pow N
  have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => -(t : ℂ) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ((h.comp_tendsto ht).congr' (Eventually.of_forall fun t => ?_) ?_)
  · simp [FormalMultilinearSeries.partialSum, binomialSeries, smul_eq_mul, mul_comm,
      sub_eq_add_neg]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [abs_of_pos (show (0 : ℝ) < t from ht)]

/-- The coefficient `(1-a)_s (b-a)_s / (s! Γ(a))` of the Kummer expansion 13.7.1. -/
@[expose]
def kummerCoeff (a b : ℂ) (s : ℕ) : ℂ :=
  pochhammer (1 - a) s * pochhammer (b - a) s / s.factorial * (Gamma a)⁻¹

/-- **The expansion of `𝐌(a,b,x)` for `re b > re a > 0`**, by Watson's lemma applied to the
Euler integral 13.4.1 after the substitution `t ↦ 1 - t`. -/
theorem hasAsymptoticExpansion_regularizedConfluent_of_re_pos {a b : ℂ} (ha : 0 < a.re)
    (hba : 0 < (b - a).re) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - b - n))
      (kummerCoeff a b) (fun x : ℝ => regularizedHGFun {a} {b} (x : ℂ)) := by
  set G : ℝ → ℂ := fun t => (t : ℂ) ^ (b - a - 1) * (1 - (t : ℂ)) ^ (a - 1) with hGdef
  set F : ℝ → ℂ := Set.indicator (Set.Iio 1) G with hFdef
  have hGint : IntegrableOn G (Set.Ioo 0 1) := by
    have h := betaIntegral_convergent (u := b - a) (v := a) hba ha
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
  have hint : IntegrableOn (fun t => Real.exp (-0 * t) • F t) (Set.Ioi 0) := by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, hFdef]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio]
    change Integrable G ((volume.restrict (Set.Ioi 0)).restrict (Set.Iio 1))
    rw [Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
    exact hGint
  have hF : ∀ N : ℕ, (fun t => F t - ∑ n ∈ Finset.range N,
      ((t : ℂ) ^ ((n : ℂ) + (b - a) - 1)) • ((-1) ^ n * Ring.choose (a - 1) n)) =O[𝓝[>] 0]
      fun t => t ^ ((N : ℝ) + (b - a).re - 1) := by
    intro N
    have h1 : (fun t : ℝ => (t : ℂ) ^ (b - a - 1)) =O[𝓝[>] 0] fun t => t ^ ((b - a).re - 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [norm_cpow_eq_rpow_re_of_pos ht, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      simp
    refine ((h1.mul (one_sub_cpow_sub_sum_isBigO (a - 1) N)).congr' ?_ ?_)
    · have h1mem : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, h1mem] with t ht ht1
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      simp only [hFdef, hGdef, Set.indicator_of_mem (show t ∈ Set.Iio 1 from ht1), smul_eq_mul,
        mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n : ℂ) + (b - a) - 1 = (n : ℂ) + (b - a - 1) by ring, Complex.cpow_add _ _ ht0,
        Complex.cpow_natCast, neg_pow]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [show (N : ℝ) + (b - a).re - 1 = ((b - a).re - 1) + N by ring, Real.rpow_add ht,
        Real.rpow_natCast]
  have hW := ((hasAsymptoticExpansion_integral_exp_smul_cpow hba hint hF).const_smul
    (1 / (Gamma a * Gamma (b - a)))).smul_left (fun x : ℝ => exp (x : ℂ))
  have hba' : ∀ k : ℕ, b - a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have ha' : ∀ k : ℕ, a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ((hW.congr' ?_).congr_scale fun n => Eventually.of_forall fun x => ?_).congr_coeff
      (congrFun ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    have hI : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) • F t =
        ∫ t in (0 : ℝ)..1, Real.exp (-x * t) • G t := by
      have hfun : (fun t => Real.exp (-x * t) • F t) =
          Set.indicator (Set.Iio 1) (fun t => Real.exp (-x * t) • G t) := by
        funext t
        by_cases ht : t < 1 <;> simp [hFdef, Set.indicator, ht]
      rw [hfun, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => exp ((x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1))
      (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at hsub
    have hcongr : ∀ t : ℝ, exp (x : ℂ) * (Real.exp (-x * t) • G t) =
        exp ((x : ℂ) * ((1 - t : ℝ) : ℂ)) * (((1 - t : ℝ) : ℂ)) ^ (a - 1) *
          (1 - (((1 - t : ℝ) : ℂ))) ^ (b - a - 1) := by
      intro t
      simp only [hGdef, Complex.real_smul, Complex.ofReal_exp]
      push_cast
      rw [show (1 : ℂ) - (1 - t) = t by ring, ← mul_assoc, ← Complex.exp_add]
      ring_nf
    have hI2 : (∫ t in (0 : ℝ)..1, exp ((x : ℂ) * ((1 - t : ℝ) : ℂ)) *
        (((1 - t : ℝ) : ℂ)) ^ (a - 1) * (1 - (((1 - t : ℝ) : ℂ))) ^ (b - a - 1)) =
        exp (x : ℂ) * ∫ t in (0 : ℝ)..1, Real.exp (-x * t) • G t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => (hcongr t).symm
    rw [regularized_euler_integral ha hba, ← hsub, hI]
    simp only [Complex.ofReal_sub, Complex.ofReal_one] at hI2 ⊢
    rw [hI2]
    ring
  · ring_nf
  · funext n
    have hG : Gamma (b - a + n) / Gamma (b - a) = pochhammer (b - a) n :=
      Gamma_add_nat_div_Gamma_eq (n := n) (b - a) hba'
    have hG0 : Gamma (b - a) ≠ 0 := Complex.Gamma_ne_zero hba'
    have hGa : Gamma a ≠ 0 := Complex.Gamma_ne_zero ha'
    simp only [Pi.smul_apply, smul_eq_mul, kummerCoeff]
    rw [show a - 1 = -(1 - a) by ring, ring_choose_neg_eq_pochhammer,
      show (n : ℂ) + (b - a) = b - a + n by ring, ← hG]
    field_simp
    have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [h1, mul_one]

/-- The leading Kummer expansion coefficient is `1/Γ(a)`. -/
theorem kummerCoeff_zero (a b : ℂ) : kummerCoeff a b 0 = (Gamma a)⁻¹ := by
  simp [kummerCoeff, pochhammer_zero]

/-- The coefficient recurrence behind the regularized 13.3.4. -/
theorem kummerCoeff_sub_one (a b : ℂ) (m : ℕ) :
    kummerCoeff (a - 1) b m = kummerCoeff a b (m + 1) - kummerCoeff a (b + 1) (m + 1) := by
  simp only [kummerCoeff]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - 1), sub_add_cancel,
    show 1 - (a - 1) = 2 - a by ring, show b - (a - 1) = b - a + 1 by ring,
    show b + 1 - a = b - a + 1 by ring, pochhammer_succ_left (1 - a),
    show 1 - a + 1 = 2 - a by ring, pochhammer_succ_left (b - a), pochhammer_succ (b - a + 1),
    Nat.factorial_succ]
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  push_cast
  field_simp
  ring

/-- The coefficient recurrence behind the regularized 13.3.2. -/
theorem kummerCoeff_b_sub_one (a b : ℂ) (m : ℕ) :
    kummerCoeff a (b - 1) (m + 1) =
      kummerCoeff a b (m + 1) + (b - 1) * kummerCoeff a b m -
        (b - a) * kummerCoeff a (b + 1) m := by
  simp only [kummerCoeff]
  rw [show b - 1 - a = b - a - 1 by ring, show b + 1 - a = b - a + 1 by ring,
    pochhammer_succ (1 - a), pochhammer_succ_left (b - a - 1), sub_add_cancel,
        pochhammer_succ (b - a),
    Nat.factorial_succ]
  have key : (b - a) * pochhammer (b - a + 1) m = pochhammer (b - a) m * (b - a + m) := by
    rw [← pochhammer_succ_left, pochhammer_succ]
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  push_cast
  field_simp
  linear_combination (pochhammer (1 - a) m * (m + 1) / Gamma a) * key

/-- Comparison of the scales `eˣ x^c` at `+∞`. -/
theorem isBigO_exp_mul_cpow {c d : ℂ} (h : c.re ≤ d.re) :
    (fun x : ℝ => exp (x : ℂ) * (x : ℂ) ^ c) =O[atTop]
      fun x : ℝ => exp (x : ℂ) * (x : ℂ) ^ d := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  rw [one_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0,
    norm_cpow_eq_rpow_re_of_pos hx0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (norm_nonneg _)

/-- For real `x > 0`, `x · (eˣ x^c) = eˣ x^{c+1}`. -/
theorem ofReal_mul_exp_mul_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) * (exp (x : ℂ) * (x : ℂ) ^ c) = exp (x : ℂ) * (x : ℂ) ^ (c + 1) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  ring

/-- `x • O(eˣ x^c) = O(eˣ x^{c+1})`. -/
theorem isBigO_ofReal_mul_of_isBigO_exp_mul_cpow {f : ℝ → ℂ} {c : ℂ}
    (h : f =O[atTop] fun x : ℝ => exp (x : ℂ) * (x : ℂ) ^ c) :
    (fun x : ℝ => (x : ℂ) * f x) =O[atTop] fun x : ℝ => exp (x : ℂ) * (x : ℂ) ^ (c + 1) :=
  ((isBigO_refl (fun x : ℝ => (x : ℂ)) atTop).mul h).congr' EventuallyEq.rfl
    (by filter_upwards [eventually_gt_atTop 0] with x hx using ofReal_mul_exp_mul_cpow hx c)

end DLMF.Confluent
end
end
