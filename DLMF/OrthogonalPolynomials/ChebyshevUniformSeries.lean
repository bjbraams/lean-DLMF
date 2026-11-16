/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.ChebyshevExpansion
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import DLMFMathlib.Analysis.Fourier.CosineKernelConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Uniform reciprocal Chebyshev expansion

Temme, *Special Functions*, Example 6.3, pp. 163–164. The coefficients of the
existing pointwise expansion also give convergence uniformly on the closed interval,
by the geometric majorant and Mathlib's uniform convergence theorem for function series.
For bounded-variation data, the general cosine-kernel Dirichlet–Jordan theorem
converges to the average of the one-sided values; cosine reflection identifies its
Fourier partial sums with the Chebyshev partial sums.
-/

public section

open Complex Filter MeasureTheory Polynomial Set
open scoped Topology

namespace DLMF.OrthogonalPolynomials

/-- The reciprocal Chebyshev expansion converges uniformly on the closed interval.
Temme, *Special Functions*, Example 6.3, (6.66), pp. 163–164
(synopsis TEM-06-16). -/
theorem tendstoUniformlyOn_chebyshevT_recip_add {a : ℝ} (ha : 1 < a) :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      (1 + 2 * ∑ n ∈ Finset.range N,
        (Real.sqrt (a ^ 2 - 1) - a) ^ (n + 1) *
          (Polynomial.Chebyshev.T ℝ (n + 1)).eval x) / Real.sqrt (a ^ 2 - 1))
      (fun x : ℝ => (a + x)⁻¹) atTop (Set.Icc (-1) 1) := by
  let s := Real.sqrt (a ^ 2 - 1)
  let l := s - a
  have hs2 : s ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsa : s < a := by nlinarith
  have hsa1 : a - 1 < s := by nlinarith
  have hl1 : |l| < 1 := by rw [abs_lt]; constructor <;> dsimp only [l] <;> linarith
  let f (n : ℕ) (x : ℝ) := (if n = 0 then 1 else 2) / s * l ^ n *
    (Chebyshev.T ℝ n).eval x
  have hmajor : Summable (fun n : ℕ => 2 / s * |l| ^ n) := by
    exact (summable_geometric_of_abs_lt_one (by simpa only [abs_abs] using hl1)).mul_left _
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) :
      ‖f n x‖ ≤ 2 / s * |l| ^ n := by
    have hT := Chebyshev.abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr hx)
    have hc : |(if n = 0 then 1 else 2) / s| ≤ 2 / s := by
      split_ifs <;> rw [abs_of_pos (by positivity)];
        exact div_le_div_of_nonneg_right (by norm_num) hs0.le
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    calc
      |(if n = 0 then 1 else 2) / s| * |l| ^ n * |(Chebyshev.T ℝ n).eval x| ≤
          (2 / s * |l| ^ n) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hT (by positivity)
          (by positivity)
      _ = _ := mul_one _
  have hu := tendstoUniformlyOn_tsum_nat hmajor hbound
  have hv : TendstoUniformlyOn (fun N : ℕ => fun x => ∑ n ∈ Finset.range N, f n x)
      (fun x => (a + x)⁻¹) atTop (Set.Icc (-1) 1) := by
    apply hu.congr_right
    intro x hx
    have h := (hasSum_chebyshevT_recip_add ha (abs_le.mpr hx)).tsum_eq
    simpa only [f, s, l, one_div, add_comm] using h
  have hsub : TendstoUniformlyOn
      (fun N : ℕ => fun x => ∑ n ∈ Finset.range (N + 1), f n x)
      (fun x => (a + x)⁻¹) atTop (Set.Icc (-1) 1) :=
    fun V hV => (tendsto_add_atTop_nat 1).eventually (hv V hV)
  apply hsub.congr
  filter_upwards [] with N x hx
  dsimp only
  have hzero : f 0 x = 1 / s := by norm_num [f, Chebyshev.T_zero]
  have hterm (j : ℕ) : f (j + 1) x = 2 / s *
      (l ^ (j + 1) * (Chebyshev.T ℝ (j + 1)).eval x) := by
    simp only [f, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_range_succ', hzero]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  dsimp only [s, l]
  ring

/-- The Chebyshev series of a function of bounded variation converges at an interior point
to its two-sided average. Temme, *Special Functions*, §6.9.2, equations (6.65)–(6.66),
pp. 163–164 (synopsis TEM-06-16). This is the Dirichlet–Jordan Fourier convergence
criterion transferred by `x = cos θ`; one-sided values are specified by their limits. -/
theorem tendsto_sum_chebyshevCoeff_of_boundedVariationOn
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (-1) 1))
    {x left right : ℝ} (hx : x ∈ Set.Ioo (-1) 1)
    (hleft : Tendsto f (nhdsWithin x (Set.Iio x)) (nhds left))
    (hright : Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds right)) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N + 1),
        (if n = 0 then 1 / 2 else 1) * chebyshevCoeff f n *
          (Polynomial.Chebyshev.T ℝ n).eval x)
      atTop (nhds ((left + right) / 2)) := by
  let g : ℝ → ℝ := fun t => f (Real.cos t)
  let θ := Real.arccos x
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hx.2
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hmapcos : MapsTo Real.cos (Icc 0 Real.pi) (Icc (-1) 1) :=
    fun t _ => ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hg1 : BoundedVariationOn g (Icc 0 Real.pi) :=
    ne_of_lt ((eVariationOn.comp_le_of_antitoneOn f Real.cos Real.antitoneOn_cos
      hmapcos).trans_lt hf.lt_top)
  have hg2 : BoundedVariationOn g (Icc Real.pi (2 * Real.pi)) := by
    have hmap : MapsTo (fun u : ℝ => 2 * Real.pi - u) (Icc Real.pi (2 * Real.pi))
        (Icc 0 Real.pi) := by
      intro u hu
      constructor <;> linarith [hu.1, hu.2]
    have hh := ne_of_lt ((eVariationOn.comp_le_of_antitoneOn g
      (fun u : ℝ => 2 * Real.pi - u) (fun _ _ _ _ h => sub_le_sub_left h _)
      hmap).trans_lt hg1.lt_top)
    simpa only [BoundedVariationOn, Function.comp_def, g, Real.cos_two_pi_sub] using hh
  have hg : BoundedVariationOn g (Icc 0 (2 * Real.pi)) := by
    have he := eVariationOn.Icc_add_Icc g (s := Set.univ) Real.pi_pos.le
      (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi) (mem_univ _)
    simp only [univ_inter] at he
    dsimp only [BoundedVariationOn]
    rw [← he]
    exact ENNReal.add_ne_top.mpr ⟨hg1, hg2⟩
  have hgc : BoundedVariationOn (fun t => (g t : ℂ)) (Icc 0 (2 * Real.pi)) := by
    exact Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hg
  have hcosL : Tendsto Real.cos (𝓝[<] θ) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcosθ ▸ Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hθ0 hθπ)] with u hu hI
    rw [← hcosθ]
    exact Real.strictAntiOn_cos ⟨hI.1.le, hI.2.le⟩ ⟨hθ0.le, hθπ.le⟩ hu
  have hcosR : Tendsto Real.cos (𝓝[>] θ) (𝓝[<] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcosθ ▸ Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hθ0 hθπ)] with u hu hI
    rw [← hcosθ]
    exact Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩ ⟨hI.1.le, hI.2.le⟩ hu
  have hlimL : Tendsto (fun t => (g t : ℂ)) (𝓝[<] θ) (𝓝 (right : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hright).comp hcosL
  have hlimR : Tendsto (fun t => (g t : ℂ)) (𝓝[>] θ) (𝓝 (left : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hleft).comp hcosR
  have hK := Real.tendsto_integral_cosinePartialSumKernel_of_boundedVariationOn_of_mem_Ioo
    hgc hθ0 (by linarith [Real.pi_pos] : θ < 2 * Real.pi) hlimL hlimR
  have hKr : Tendsto (fun N : ℕ => (1 / Real.pi) * ∫ t in (0 : ℝ)..2 * Real.pi,
      g t * Real.cosinePartialSumKernel N (t - θ)) atTop (𝓝 ((left + right) / 2)) := by
    rw [← tendsto_ofReal_iff]
    convert hK using 1
    · funext N
      simp only [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
      congr 1
      push_cast
      rfl
    · congr 1
      push_cast
      ring
  have hi : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    hg.intervalIntegrable
      (by simp only [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), subset_refl])
  have hreflection (H : ℝ → ℝ) (hH : IntervalIntegrable H volume 0 (2 * Real.pi))
      (e : ℝ) (he : ∀ t, H (2 * Real.pi - t) = e * H t) :
      (∫ t in (0 : ℝ)..2 * Real.pi, H t) = (1 + e) * ∫ t in (0 : ℝ)..Real.pi, H t := by
    have hmid : Real.pi ∈ uIcc (0 : ℝ) (2 * Real.pi) := by
      rw [uIcc_of_le (by positivity)]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hH1 := hH.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid)
    have hH2 := hH.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc)
    have hr := intervalIntegral.integral_comp_sub_left H (2 * Real.pi)
      (a := 0) (b := Real.pi)
    simp only [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hr
    simp_rw [he] at hr
    rw [intervalIntegral.integral_const_mul] at hr
    rw [← intervalIntegral.integral_add_adjacent_intervals hH1 hH2, ← hr]
    ring
  have hI (n : ℕ) : (∫ t in (0 : ℝ)..2 * Real.pi, g t * Real.cos (n * t)) =
      2 * ∫ t in (0 : ℝ)..Real.pi, g t * Real.cos (n * t) := by
    have hsym (t : ℝ) : g (2 * Real.pi - t) * Real.cos (n * (2 * Real.pi - t)) =
        1 * (g t * Real.cos (n * t)) := by
      dsimp only [g]
      rw [Real.cos_two_pi_sub, mul_sub, Real.cos_nat_mul_two_pi_sub]
      ring
    simpa only [one_add_one_eq_two] using hreflection (fun t => g t * Real.cos (n * t))
      (hi.mul_continuousOn (by fun_prop)) 1 hsym
  have hJ (n : ℕ) : (∫ t in (0 : ℝ)..2 * Real.pi, g t * Real.sin (n * t)) = 0 := by
    have hsym (t : ℝ) : g (2 * Real.pi - t) * Real.sin (n * (2 * Real.pi - t)) =
        -1 * (g t * Real.sin (n * t)) := by
      dsimp only [g]
      rw [Real.cos_two_pi_sub, mul_sub, Real.sin_nat_mul_two_pi_sub]
      ring
    simpa only [add_neg_cancel, zero_mul] using hreflection (fun t => g t * Real.sin (n * t))
      (hi.mul_continuousOn (by fun_prop)) (-1) hsym
  have hI0 : (∫ t in (0 : ℝ)..2 * Real.pi, g t) =
      2 * ∫ t in (0 : ℝ)..Real.pi, g t := by simpa using hI 0
  have hT (n : ℕ) : (Chebyshev.T ℝ n).eval x = Real.cos (n * θ) := by
    rw [← hcosθ]
    simpa only [Int.cast_natCast] using Chebyshev.T_real_cos θ (n : ℤ)
  refine hKr.congr fun N => ?_
  have he := Real.integral_mul_cosinePartialSumKernel_eq (K := ℝ) hi θ N
  simp only [RCLike.ofReal_real_eq_id, id_eq] at he
  rw [he, hI0]
  simp_rw [hI, hJ]
  simp only [mul_zero, add_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Chebyshev.T_zero,
    Polynomial.eval_one, chebyshevCoeff, hT, ite_true, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ite_false, one_mul]
  rw [mul_add, Finset.mul_sum]
  conv_rhs => rw [add_comm]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · simp only [g, mul_one]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [g]
    ring

end DLMF.OrthogonalPolynomials
