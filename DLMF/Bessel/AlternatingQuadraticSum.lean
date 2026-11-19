/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import DLMF.Core.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Analysis.Asymptotics.Defs
import DLMF.Bessel.RayIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Alternating quadratic sums and Macdonald functions

Olver, *Asymptotics and Special Functions*, Chapter 8, §7, pp. 302–304.
The left series is an ordinary symmetric limit, which includes conditionally
convergent orders. The right series converges absolutely and locally uniformly in
the right half-plane. Its finite truncations have exponentially small tails on
proper closed right subsectors. Every power is principal, continued from positive `z`.
-/

public noncomputable section

open Complex Filter Finset
open scoped Real Topology Asymptotics

namespace DLMF.Bessel

/-- The Macdonald series for the alternating quadratic sum converges normally,
locally uniformly in both complex parameters in their right half-planes.
Olver, Chapter 8, §7, pp. 302–304. -/
theorem summableLocallyUniformlyOn_norm_alternatingQuadratic_macdonald :
    SummableLocallyUniformlyOn
      (fun k : ℕ => fun p : ℂ × ℂ =>
        ‖((k : ℂ) + 1 / 2) ^ (p.1 - 1 / 2) *
          besselK (p.1 - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * p.2)‖)
      {p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re} := by
  refine ⟨fun p => ∑' k : ℕ, ‖((k : ℂ) + 1 / 2) ^ (p.1 - 1 / 2) *
    besselK (p.1 - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * p.2)‖, ?_⟩
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro p hp
  let σ : ℝ := |p.1.re - 1 / 2| + 1
  let ε : ℝ := p.2.re / 2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hε : 0 < ε := div_pos hp.2 two_pos
  obtain ⟨m, hm⟩ := exists_nat_ge σ
  let U : Set (ℂ × ℂ) := {q | |q.1.re - 1 / 2| < σ ∧ ε < q.2.re}
  have hU : U ∈ 𝓝[{p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re}] p := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((continuous_re.comp continuous_fst).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by dsimp only [σ, Function.comp_apply, Pi.sub_apply]; linarith) |>.and
      (continuous_const.continuousAt.eventually_lt (continuous_re.comp continuous_snd).continuousAt
        (by dsimp only [ε]; linarith [hp.2]))
  let C : ℝ := Real.Gamma σ * ((2 * Real.pi * ε) / 4) ^ (-σ)
  have hC : 0 ≤ C := mul_nonneg (Real.Gamma_pos_of_pos hσ).le
    (Real.rpow_nonneg (by positivity) _)
  have hc : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hb : Summable (fun k : ℕ => (C * 2 ^ m) *
      ((k : ℝ) ^ m * Real.exp (-(Real.pi * ε) * k))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul m hc).mul_left _
  refine ⟨U, hU, HasSumUniformlyOn.of_norm_le_summable_eventually hb ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk q hq
  let r : ℝ := (k : ℝ) + 1 / 2
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ r := by dsimp only [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have horder : |(q.1 - 1 / 2).re| ≤ σ := by
    have he : (q.1 - (1 / 2 : ℂ)).re = q.1.re - 1 / 2 := by simp
    simpa only [he] using hq.1.le
  have harg : 2 * Real.pi * ((k : ℂ) + 1 / 2) * q.2 =
      (2 * Real.pi * q.2) * (r : ℂ) := by dsimp only [r]; push_cast; ring
  have hargRe : 2 * Real.pi * ε ≤ (2 * Real.pi * q.2).re := by
    have he : (2 * (Real.pi : ℂ) * q.2).re = 2 * Real.pi * q.2.re := by simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hq.2.le (mul_nonneg two_pos.le Real.pi_pos.le)
  have hK := norm_besselK_mul_ofReal_le_exp (μ := q.1 - 1 / 2)
    (a := 2 * Real.pi * q.2) hσ horder (by positivity : 0 < 2 * Real.pi * ε) hargRe hr
  have hpower : ‖((k : ℂ) + 1 / 2) ^ (q.1 - 1 / 2)‖ ≤ 2 ^ m * (k : ℝ) ^ m := by
    have hbase : (k : ℂ) + 1 / 2 = (r : ℂ) := by dsimp only [r]; push_cast; rfl
    rw [hbase, norm_cpow_eq_rpow_re_of_pos hr0]
    have he : (q.1 - 1 / 2).re ≤ (m : ℝ) :=
      (le_abs_self _).trans (horder.trans hm)
    calc
      r ^ (q.1 - 1 / 2).re ≤ r ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hr he
      _ = r ^ m := Real.rpow_natCast r m
      _ ≤ (2 * (k : ℝ)) ^ m := pow_le_pow_left₀ hr0.le (by dsimp only [r]; linarith) m
      _ = _ := by rw [mul_pow]
  have hexp : Real.exp (-(2 * Real.pi * ε * r / 2)) ≤
      Real.exp (-(Real.pi * ε) * k) := by
    apply Real.exp_le_exp.mpr
    have hkr : (k : ℝ) ≤ r := by dsimp only [r]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hkr hc.le]
  rw [Real.norm_eq_abs, abs_norm, norm_mul, harg]
  calc
    _ ≤ (2 ^ m * (k : ℝ) ^ m) * (C * Real.exp (-(2 * Real.pi * ε * r / 2))) :=
      mul_le_mul hpower hK (norm_nonneg _) (by positivity)
    _ ≤ (2 ^ m * (k : ℝ) ^ m) * (C * Real.exp (-(Real.pi * ε) * k)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (by positivity)
    _ = _ := by ring

/-- The alternating two-sided quadratic sum equals the half-integer Macdonald
series. The left side is a symmetric ordinary limit; absolute convergence of that
left side is not assumed. Olver, Chapter 8, §7, pp. 302–304. -/
theorem tendsto_alternatingQuadraticSum_eq_macdonald {α z : ℂ}
    (hα : 0 < α.re) (hz : 0 < z.re) :
    Tendsto
      (fun N : ℕ => ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        (-1 : ℂ) ^ j / (z ^ 2 + (j : ℂ) ^ 2) ^ α)
      atTop
      (𝓝 (4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α *
        ∑' k : ℕ, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z))) := by
  sorry

/-- Every fixed Macdonald truncation leaves a tail at the next exponential scale,
uniformly on a proper closed right-half-plane sector. Olver, Chapter 8, §7,
pp. 302–304. This is an absolute error, including at zeros of a truncated sum. -/
theorem isBigO_alternatingQuadratic_macdonald_tail {α : ℂ} (hα : 0 < α.re)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    (fun z : ℂ => 4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α *
      ((∑' k : ℕ, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)) -
        ∑ k ∈ range N, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)))
      =O[DLMF.Core.sector (Real.pi / 2 - δ)]
        (fun z : ℂ => z ^ (-α) * exp (-2 * Real.pi * ((N : ℂ) + 1 / 2) * z)) := by
  let ε : ℝ := Real.sin δ
  let r₀ : ℝ := (N : ℝ) + 1 / 2
  let A : ℝ := Real.sqrt Real.pi * Real.exp ((α - 1 / 2).re ^ 2)
  let b : ℕ → ℝ := fun k => ((k : ℝ) + r₀) ^ (α.re - 1) * Real.exp (-(2 * Real.pi) * k)
  have hε : 0 < ε := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb : Summable b := by
    obtain ⟨m, hm⟩ := exists_nat_ge (α.re - 1)
    have hg := (Real.summable_pow_mul_exp_neg_nat_mul m
      (mul_pos two_pos Real.pi_pos)).mul_left ((1 + r₀) ^ m)
    apply hg.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr : 1 ≤ (k : ℝ) + r₀ := by linarith
    have hpow : ((k : ℝ) + r₀) ^ (α.re - 1) ≤ (1 + r₀) ^ m * (k : ℝ) ^ m := by
      calc
        _ ≤ ((k : ℝ) + r₀) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hm
        _ = ((k : ℝ) + r₀) ^ m := Real.rpow_natCast _ _
        _ ≤ ((1 + r₀) * (k : ℝ)) ^ m := by
          apply pow_le_pow_left₀ (by positivity) _ m
          nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hkreal)]
        _ = _ := by rw [mul_pow]
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(2 * Real.pi) * k)).le]
  let S : ℝ := ∑' k : ℕ, b k
  let C : ℝ := ‖4 * (Real.pi : ℂ) ^ α / Gamma α‖ *
    (A * (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * S)
  apply Asymptotics.IsBigO.of_bound C
  rw [DLMF.Core.sector, eventually_inf_principal]
  filter_upwards [(tendsto_comap : Tendsto (norm : ℂ → ℝ) (comap norm atTop) atTop).eventually
    (eventually_ge_atTop (max 1 ε⁻¹))] with z hz hsector
  have hz0 : z ≠ 0 := hsector.1
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : ε ≤ Real.cos (arg z) := by
    dsimp only [ε]
    rw [← Real.cos_pi_div_two_sub]
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg (arg z)) (by linarith [Real.pi_pos]) hsector.2
  have hre : ε * ‖z‖ ≤ z.re := by
    rw [← norm_mul_cos_arg z]
    nlinarith [mul_le_mul_of_nonneg_left hcos hzn.le]
  have hzre : 1 ≤ z.re := by
    have hlarge := (le_max_right 1 ε⁻¹).trans hz
    have h := mul_le_mul_of_nonneg_left hlarge hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    exact h.trans hre
  let T : ℕ → ℂ := fun k => ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
    besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)
  have hnormal := summableLocallyUniformlyOn_norm_alternatingQuadratic_macdonald
  have hsum : Summable T :=
    (hnormal.summable (x := (α, z)) ⟨hα, zero_lt_one.trans_le hzre⟩).of_norm
  have htail : Summable (fun k : ℕ => T (k + N)) := hsum.comp_injective
    (fun _ _ h => Nat.add_right_cancel h)
  have htail_eq : (∑' k : ℕ, T k) - ∑ k ∈ Finset.range N, T k =
      ∑' k : ℕ, T (k + N) := by rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let D : ℝ := A * (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) *
    ‖z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * Real.pi * r₀ * z.re))
  have hterm (k : ℕ) : ‖T (k + N)‖ ≤ D * b k := by
    let r : ℝ := (k : ℝ) + r₀
    have hr : 0 < r := by dsimp only [r]; positivity
    have hrearg : ((2 * Real.pi * z) * (r : ℂ)).re = 2 * Real.pi * z.re * r := by simp
    have hlarge : 1 ≤ ((2 * Real.pi * z) * (r : ℂ)).re := by
      rw [hrearg]
      have hrhalf : 1 / 2 ≤ r := by
        dsimp only [r, r₀]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hcr : 1 ≤ 2 * Real.pi * r := by
        nlinarith [mul_le_mul_of_nonneg_left hrhalf
          (mul_nonneg two_pos.le Real.pi_pos.le)]
      have h := mul_le_mul_of_nonneg_left hzre (by positivity : 0 ≤ 2 * Real.pi * r)
      nlinarith [hcr, h]
    have hk := norm_cpow_mul_besselK_mul_ofReal_le_exp
      (ν := α - 1 / 2) (a := 2 * Real.pi * z) hr hlarge
    have hbase : ((k + N : ℕ) : ℂ) + 1 / 2 = (r : ℂ) := by
      dsimp only [r, r₀]
      push_cast
      ring_nf
    have harg : 2 * Real.pi * ((k + N : ℕ) + 1 / 2 : ℂ) * z =
        (2 * Real.pi * z) * (r : ℂ) := by rw [hbase]; ring_nf
    have hrec : (2 * Real.pi * z).re = 2 * Real.pi * z.re := by simp
    have hp : (2 * Real.pi * z).re ^ (-(1 / 2 : ℝ)) ≤
        (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [hrec, ← Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi * ε) hzn.le]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · nlinarith [mul_le_mul_of_nonneg_left hre (mul_nonneg two_pos.le Real.pi_pos.le)]
      · norm_num
    have hpow : (α - 1 / 2).re - 1 / 2 = α.re - 1 := by simp; ring_nf
    have hexp : Real.exp (-((2 * Real.pi * z).re * r)) ≤
        Real.exp (-(2 * Real.pi * r₀ * z.re)) * Real.exp (-(2 * Real.pi) * k) := by
      rw [← Real.exp_add, hrec]
      apply Real.exp_le_exp.mpr
      dsimp only [r]
      nlinarith [mul_nonneg (sub_nonneg.mpr hzre) (Nat.cast_nonneg k)]
    dsimp only [T]
    rw [harg, hbase]
    calc
      _ ≤ A * (2 * Real.pi * z).re ^ (-(1 / 2 : ℝ)) * r ^ (α.re - 1) *
          Real.exp (-((2 * Real.pi * z).re * r)) := by simpa only [A, hpow] using hk
      _ ≤ A * ((2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ))) *
          r ^ (α.re - 1) * (Real.exp (-(2 * Real.pi * r₀ * z.re)) *
            Real.exp (-(2 * Real.pi) * k)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA)
            (Real.rpow_nonneg hr.le _)) hexp (Real.exp_pos _).le (by positivity)
      _ = D * b k := by dsimp only [D, b, r]; ring_nf
  have hnorm : ‖∑' k : ℕ, T (k + N)‖ ≤ D * S := by
    calc
      _ ≤ ∑' k : ℕ, ‖T (k + N)‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' k : ℕ, D * b k := htail.norm.tsum_le_tsum hterm (hb.mul_left D)
      _ = _ := by rw [tsum_mul_left]
  have hpow : ‖z ^ (1 / 2 - α)‖ * ‖z‖ ^ (-(1 / 2 : ℝ)) = ‖z ^ (-α)‖ := by
    rw [← norm_cpow_real z (-(1 / 2 : ℝ)), ← norm_mul, ← cpow_add _ _ hz0]
    congr 1
    push_cast
    ring_nf
  have hexp : ‖exp (-2 * Real.pi * ((N : ℂ) + 1 / 2) * z)‖ =
      Real.exp (-(2 * Real.pi * r₀ * z.re)) := by
    rw [norm_exp]
    dsimp only [r₀]
    congr 1
    simp
  have hform : 4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α =
      (4 * (Real.pi : ℂ) ^ α / Gamma α) * z ^ (1 / 2 - α) := by ring_nf
  rw [hform, htail_eq, norm_mul, norm_mul, norm_mul, hexp]
  calc
    _ ≤ (‖4 * (Real.pi : ℂ) ^ α / Gamma α‖ * ‖z ^ (1 / 2 - α)‖) * (D * S) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by dsimp only [C, D]; rw [← hpow]; ring_nf

end DLMF.Bessel
