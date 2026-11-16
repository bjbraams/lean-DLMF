/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Elementary
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import DLMF.Bessel.HankelAndNormalConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Uniform convergence of Bessel generating series

Temme, *Special Functions* (1996), Chapter 9, (9.20)–(9.24), (9.33)–(9.34),
pp. 229–235, synopses TEM-09-05 and TEM-09-07. Bilateral sums use symmetric
finite cutoffs; the existing `HasSum` results also give absolute convergence.
Joint normal convergence
implies locally uniform convergence of symmetric cutoffs; a summable majorant gives
uniform convergence of the cosine series over the entire real angle.
-/

public noncomputable section
open Complex Filter Finset
open scoped Topology
namespace DLMF.Bessel

/-- The J generating series converges locally uniformly on the punctured generating plane,
Temme (9.20)–(9.24), synopsis TEM-09-05. -/
theorem tendstoLocallyUniformlyOn_sum_besselJ_generating (z : ℂ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun t : ℂ => ∑ m ∈ Icc (-(N : ℤ)) N, besselJ m z * t ^ m)
      (fun t : ℂ => exp (z * (t - t⁻¹) / 2)) atTop {t : ℂ | t ≠ 0} := by
  obtain ⟨f, hf⟩ := summableLocallyUniformlyOn_besselJ_generating
  have hpoint (p : ℂ × ℂ) (hp : p ∈ {p : ℂ × ℂ | p.2 ≠ 0}) :
      f p = exp (p.1 * (p.2 - p.2⁻¹) / 2) := by
    have hsum := hasSum_besselJ_generating_function p.1 p.2 hp
    rw [show p.1 / 2 * (p.2 - p.2⁻¹) = p.1 * (p.2 - p.2⁻¹) / 2 by ring] at hsum
    exact tendsto_nhds_unique (hf.tendsto_at hp) hsum
  have hlimit := hf.congr_right hpoint
  have hfixed := hlimit.comp (t := {t : ℂ | t ≠ 0}) (fun t : ℂ => (z, t)) (fun t ht => ht)
    (continuous_const.prodMk continuous_id).continuousOn
  intro u hu t ht
  obtain ⟨U, hU, hbound⟩ := hfixed u hu t ht
  exact ⟨U, hU, (Finset.tendsto_Icc_neg (R := ℤ)).eventually hbound⟩

/-- The I generating series converges locally uniformly on the punctured generating plane,
Temme (9.33)–(9.34), synopsis TEM-09-07. -/
theorem tendstoLocallyUniformlyOn_sum_besselI_generating (z : ℂ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun t : ℂ => ∑ m ∈ Icc (-(N : ℤ)) N, besselI m z * t ^ m)
      (fun t : ℂ => exp (z * (t + t⁻¹) / 2)) atTop {t : ℂ | t ≠ 0} := by
  obtain ⟨f, hf⟩ := summableLocallyUniformlyOn_besselI_generating
  have hpoint (p : ℂ × ℂ) (hp : p ∈ {p : ℂ × ℂ | p.2 ≠ 0}) :
      f p = exp (p.1 * (p.2 + p.2⁻¹) / 2) := by
    have hsum := hasSum_besselI_generating_function p.1 p.2 hp
    rw [show p.1 / 2 * (p.2 + p.2⁻¹) = p.1 * (p.2 + p.2⁻¹) / 2 by ring] at hsum
    exact tendsto_nhds_unique (hf.tendsto_at hp) hsum
  have hlimit := hf.congr_right hpoint
  have hfixed := hlimit.comp (t := {t : ℂ | t ≠ 0}) (fun t : ℂ => (z, t)) (fun t ht => ht)
    (continuous_const.prodMk continuous_id).continuousOn
  intro u hu t ht
  obtain ⟨U, hU, hbound⟩ := hfixed u hu t ht
  exact ⟨U, hU, (Finset.tendsto_Icc_neg (R := ℤ)).eventually hbound⟩

/-- The I cosine series converges uniformly in the whole real angle,
Temme (9.33)–(9.34), synopsis TEM-09-07. -/
theorem tendstoUniformly_sum_besselI_cos (z : ℂ) :
    TendstoUniformly
      (fun N : ℕ => fun θ : ℝ => besselI 0 z + 2 * ∑ n ∈ range N,
        besselI (n + 1) z * Real.cos ((n + 1) * θ))
      (fun θ : ℝ => exp (z * Real.cos θ)) atTop := by
  have hs : Summable (fun n : ℕ => ‖besselI (n + 1) z‖) := by
    have hi : Summable (fun n : ℤ => ‖besselI n z‖) := by
      simpa only [one_zpow, mul_one] using
        (hasSum_besselI_generating_function z 1 one_ne_zero).summable.norm
    have hn : Summable (fun n : ℕ => ‖besselI (n : ℂ) z‖) := by
      simpa only [Function.comp_def, Int.cast_natCast] using hi.comp_injective
        (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℤ)))
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hn
  have hb (n : ℕ) (θ : ℝ) :
      ‖2 * besselI (n + 1) z * (Real.cos ((n + 1) * θ) : ℂ)‖ ≤
        2 * ‖besselI (n + 1) z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hu := tendstoUniformly_tsum_nat (hs.mul_left 2) hb
  have hsum (θ : ℝ) : (∑' n : ℕ, 2 * besselI (n + 1) z *
      (Real.cos ((n + 1) * θ) : ℂ)) = exp (z * Real.cos θ) - besselI 0 z := by
    simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_add, Complex.ofReal_one, Nat.cast_add, Nat.cast_one] using
      (hasSum_besselI_cos z θ).tsum_eq
  simp_rw [hsum] at hu
  have htrans : UniformContinuous (fun a : ℂ => besselI 0 z + a) :=
    uniformContinuous_const.add uniformContinuous_id
  have h := htrans.comp_tendstoUniformly hu
  convert h using 1
  · ext N θ
    simp only [Function.comp_def]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  · ext θ
    simp only [Function.comp_def]
    ring

end DLMF.Bessel
