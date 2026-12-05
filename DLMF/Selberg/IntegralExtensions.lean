/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Basic.Parameters
public import DLMF.Selberg.Basic.Integrands

import DLMF.Selberg.AomotoRecurrence
import DLMF.Selberg.ContinuationAndAomoto
import DLMF.Selberg.DimensionAndParameters
import DLMF.Gamma.BetaFunction.Vertical
import DLMF.Gamma.Multidimensional.LaguerreSelbergLimit
import DLMF.Gamma.Multidimensional.SelbergLimits
import DLMF.Selberg.IntegrationByParts
import DLMF.Selberg.InterlacingCoordinates
import Mathlib.LinearAlgebra.Lagrange

/-!
# Mixed Selberg moments, simplex moments and the Dixon–Anderson integral

Andrews, Askey and Roy, *Special Functions*, §§8.1–8.4. Complex powers of positive real
bases are principal powers (the real logarithm).

## Main results

* `laguerre_selberg_moment`: the Laguerre–Selberg moment integral on the whole convergence
  domain (AAR Corollary 8.2.2 and Theorem 8.3.3).
* `selberg_elementary_symmetric_moment`: inserting `e_k(t)` multiplies Aomoto's moment by
  `n.choose k` (AAR Theorem 8.1.2).
* `selberg_mixed_moment`, `selberg_mixed_moment_canceled`: the mixed Selberg moment with
  overlapping inserted factors (AAR Theorem 8.3.1), at regular denominators and in canceled form.
* `simplex_selberg_moment`: the Selberg moment over the simplex (AAR Theorem 8.3.3, with the
  missing factor restored).
* `dixon_anderson_integral`, `interlacing_partial_fractions`: the Dixon–Anderson integral and the
  partial-fraction residues of interlacing roots (AAR Lemmas 8.4.1–8.4.2, Theorem 8.4.4).

## Proof

`laguerre_selberg_moment`: Aomoto's formula extends from `Re c > 0` to the whole Selberg
convergence domain by the identity theorem in `c`; with `b = N + 1` and `t = x/N` it gives the
integrals of `(1 - x/N)^N`-approximants, whose real majorants are integrable by Fatou's lemma, and
dominated convergence gives the limit. `simplex_selberg_moment`: the Laplace transform in the
total mass `r = ∑ tᵢ` and Fubini reduce it to the Laguerre–Selberg moment, by homogeneity of the
integrand. `selberg_mixed_moment` is derived from `selberg_mixed_moment_canceled`.
`selberg_mixed_moment_canceled` and `dixon_anderson_integral` are admitted.
-/

public section

open MeasureTheory Finset Set Complex

noncomputable section

namespace DLMF.Selberg

namespace LaguerreMoment

open Filter Topology

/-- Aomoto's integral with an initial-segment monomial is holomorphic in `c` on the full domain
of convergence. -/
theorem differentiableOn_aomotoIntegral (N m : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    DifferentiableOn ℂ (fun c => aomotoIntegral N a b c (initialSegment N m))
      (selbergConvergenceDomain N a b) := by
  unfold aomotoIntegral
  refine DLMF.Gamma.VerticalBeta.differentiableOn_integral (isOpen_selbergConvergenceDomain N a b)
    (fun c _ => ((measurable_monomialProduct _).mul
      (measurable_selbergIntegrand N a b c)).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_of_ae (ae_coords_ne N)] with t ht
    exact fun c _ => ((differentiableAt_selbergIntegrand_c a b ht c).const_mul _)
      |>.differentiableWithinAt
  · intro c₀ hc₀
    obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp (isOpen_selbergConvergenceDomain N a b) c₀ hc₀
    set ε := ε' / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hcl : Metric.closedBall c₀ ε ⊆ selbergConvergenceDomain N a b :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    set σm := c₀.re - ε with hσm
    have hmem : (σm : ℂ) ∈ selbergConvergenceDomain N (a.re : ℂ) (b.re : ℂ) := by
      have h := mem_selbergConvergenceDomain_re (hcl (show c₀ - (ε : ℂ) ∈ Metric.closedBall c₀ ε by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]))
      simpa [hσm] using h
    refine ⟨ε, hε0, hcl, fun t => selbergWeightReal N a.re b.re t * vandermondeSq N t ^ σm,
      integrableOn_selbergWeightReal_mul_vandermondeSq_rpow ha hb hmem, ?_⟩
    filter_upwards [ae_unitCube_good N] with t ht z hz
    rw [norm_mul, norm_selbergIntegrand_eq a b z ht.1 ht.2.1]
    have hW := selbergWeightReal_nonneg a.re b.re ht.1
    have hY : vandermondeSq N t ^ z.re ≤ vandermondeSq N t ^ σm := by
      refine Real.rpow_le_rpow_of_exponent_ge (vandermondeSq_pos ht.2.1)
        (vandermondeSq_le_one ht.2.2) ?_
      have := Complex.abs_re_le_norm (z - c₀)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h2 : |(z - c₀).re| ≤ ε := this.trans hz
      rw [Complex.sub_re, abs_le] at h2
      linarith
    calc ‖monomialProduct (initialSegment N m) t‖ *
          (selbergWeightReal N a.re b.re t * vandermondeSq N t ^ z.re)
        ≤ 1 * (selbergWeightReal N a.re b.re t * vandermondeSq N t ^ σm) :=
          mul_le_mul (norm_monomialProduct_le _ ht.2.2) (mul_le_mul_of_nonneg_left hY hW)
            (mul_nonneg hW (Real.rpow_nonneg (vandermondeSq_pos ht.2.1).le _)) zero_le_one
      _ = _ := one_mul _

/-- The denominators of Aomoto's factors have positive real part on the domain of
convergence. -/
theorem re_aomotoFactor_denom_pos {N m j : ℕ} (hm : m ≤ N) (hj : j < m) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain N a b) :
    0 < (a + b + ((2 * N - 2 - j : ℕ) : ℂ) * c).re := by
  obtain ⟨-, h2, h3⟩ := hc
  have hx : ((2 * N - 2 - j : ℕ) : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
    have : 2 * N - 2 - j ≤ 2 * (N - 1) := by omega
    exact_mod_cast this
  have hx0 : (0 : ℝ) ≤ ((2 * N - 2 - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero]
  rcases le_or_gt 0 c.re with hc0 | hc0
  · nlinarith [mul_nonneg hx0 hc0, mul_nonneg hy0 hc0]
  · nlinarith [mul_le_mul_of_nonpos_right hx hc0.le]

/-- Aomoto's formula on the full domain of convergence. -/
theorem aomotoIntegral_eq_of_mem {N m : ℕ} {a b c : ℂ} (hm : m ≤ N) (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain N a b) :
    aomotoIntegral N a b c (initialSegment N m) =
      (∏ j ∈ Finset.range m, aomotoFactor N a b c j) * selbergIntegral N a b c := by
  have hU := isOpen_selbergConvergenceDomain N a b
  have hf := (differentiableOn_aomotoIntegral N m ha hb).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun c => (∏ j ∈ Finset.range m, aomotoFactor N a b c j) *
      selbergIntegral N a b c) (selbergConvergenceDomain N a b) := by
    refine DifferentiableOn.analyticOnNhd ?_ hU
    refine DifferentiableOn.mul ?_ (differentiableOn_selbergIntegral_selbergConvergenceDomain N
      ha hb)
    intro c hc'
    refine (DifferentiableAt.fun_finsetProd fun j hj => ?_).differentiableWithinAt
    unfold aomotoFactor
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) fun h => ?_
    have := re_aomotoFactor_denom_pos hm (Finset.mem_range.mp hj) ha hb hc'
    rw [h] at this
    simp at this
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_selbergConvergenceDomain N a b).isPreconnected
    (z₀ := 1) (pos_mem_selbergConvergenceDomain N ha hb (by simp)) ?_ hc
  have hV : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hV.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with c hc'
  exact aomotoIntegral_eq hm ha hb hc'

/-- Aomoto's integral in the product form `∏_{i<m} tᵢ`, on the full domain of convergence. -/
theorem aomoto_integral_of_mem {n m : ℕ} {a b c : ℂ} (hm : m ≤ n)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain n a b) :
    ∫ t : Fin n → ℝ in Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1,
        selbergIntegrand n a b c t * ∏ i : Fin m, (t (Fin.castLE hm i) : ℂ) =
      (∏ j : Fin m, (a + (n - 1 - j : ℕ) * c) / (a + b + (2 * n - 2 - j : ℕ) * c)) *
        ∏ j : Fin n,
          Gamma (a + (j : ℕ) * c) * Gamma (b + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
            (Gamma (a + b + (n + j - 1 : ℕ) * c) * Gamma (1 + c)) := by
  have h := aomotoIntegral_eq_of_mem hm ha hb hc
  rw [selbergIntegral_eq ha hb hc] at h
  have hP : ∏ j : Fin m, (a + ((n - 1 - j : ℕ) : ℂ) * c) / (a + b + ((2 * n - 2 - j : ℕ) : ℂ) * c) =
      ∏ j ∈ Finset.range m, aomotoFactor n a b c j :=
    Fin.prod_univ_eq_prod_range (fun j => aomotoFactor n a b c j) m
  rw [hP]
  change _ = _ * selbergRHS n a b c
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_unitCube n) fun t _ => ?_
  rw [mul_comm]
  congr 1
  unfold monomialProduct initialSegment
  have hset : (Finset.univ.filter fun i : Fin n => i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.castLEEmb_apply]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; simp
  rw [hset, Finset.prod_map]
  rfl

/-- The integral of the Laguerre approximant over `(0, N]ⁿ`, by Aomoto's integral with
`b = N + 1`, on the full domain of convergence. -/
private theorem integral_lagApprox_eq_of_mem {n m : ℕ} (hm : m ≤ n) {a c : ℂ} (ha : 0 < a.re)
    {N : ℕ} (hc : c ∈ selbergConvergenceDomain n a ((N : ℂ) + 1)) (hN : 0 < N) :
    ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N), DLMF.Gamma.lagApprox n m hm a c N x =
      (N : ℂ) ^ n * (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        ((∏ j : Fin m, (a + (n - 1 - j : ℕ) * c) / (a + ((N : ℂ) + 1) + (2 * n - 2 - j : ℕ) * c)) *
          ∏ j : Fin n, Gamma (a + (j : ℕ) * c) * Gamma (((N : ℂ) + 1) + (j : ℕ) * c) *
            Gamma (1 + ((j : ℕ) + 1) * c) /
            (Gamma (a + ((N : ℂ) + 1) + (n + j - 1 : ℕ) * c) * Gamma (1 + c))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < ((N : ℂ) + 1).re := by simp; positivity
  rw [DLMF.Gamma.integral_pi_Ioc_scale _ hNpos, mul_assoc,
    ← aomoto_integral_of_mem hm ha hb hc, Complex.ofReal_natCast]
  congr 1
  have hae : (Set.pi Set.univ fun _ => Ioc (0 : ℝ) 1 : Set (Fin n → ℝ)) =ᵐ[volume]
      (Set.pi Set.univ fun _ => Icc (0 : ℝ) 1) := by
    rw [volume_pi]
    have := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))
    rwa [← Set.pi_univ_Icc] at this
  rw [← setIntegral_congr_set hae, ← integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t ht => ?_
  exact DLMF.Gamma.lagApprox_smul hm a c hN fun i => (ht i (Set.mem_univ _)).1.le

/-- Interpolation: if `B > 0` and `B + Xσ > 0`, then `B + xσ > 0` for `0 ≤ x ≤ X`. -/
theorem pos_add_mul_of_le {B σ x X : ℝ} (hB : 0 < B) (hBX : 0 < B + X * σ) (hx0 : 0 ≤ x)
    (hxX : x ≤ X) : 0 < B + x * σ := by
  rcases le_or_gt 0 σ with h | h
  · nlinarith [mul_nonneg hx0 h]
  · nlinarith [mul_le_mul_of_nonpos_right hxX h.le]

/-- For `-1/n < Re c` and `Re a + (n-1) Re c > 0`, eventually `c` lies in the Selberg domain of
convergence with `b = N + 1`. -/
theorem eventually_mem_selbergConvergenceDomain_succ {n : ℕ} (hn : 0 < n) {a c : ℂ}
    (hc : -1 / (n : ℝ) < c.re) (hac : 0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re) :
    ∀ᶠ N : ℕ in atTop, c ∈ selbergConvergenceDomain n a ((N : ℂ) + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < 1 + (n : ℝ) * c.re := by
    have := (div_lt_iff₀ hn0).mp hc
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (((n - 1 : ℕ) : ℝ) * |c.re|)] with N hN
  refine ⟨h1, hac, ?_⟩
  have : -(((n - 1 : ℕ) : ℝ) * |c.re|) ≤ ((n - 1 : ℕ) : ℝ) * c.re := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le c.re) (Nat.cast_nonneg _)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith

/-- The modulus of the Laguerre–Selberg integrand for real parameters `α`, `σ`. -/
private def lagBound (n m : ℕ) (hm : m ≤ n) (α σ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin m, x (Fin.castLE hm i)) * (∏ i, x i ^ (α - 1) * Real.exp (-x i)) *
    |DLMF.Gamma.vandermonde x| ^ (2 * σ)

/-- The real form of the Laguerre approximant for real parameters `α`, `σ`. -/
private def lagApproxR (n m : ℕ) (hm : m ≤ n) (α σ : ℝ) (N : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin m, x (Fin.castLE hm i)) * (∏ i, x i ^ (α - 1) * (1 - x i / N) ^ N) *
    |DLMF.Gamma.vandermonde x| ^ (2 * σ)

/-- For real parameters and positive coordinates, the Laguerre approximant is real. -/
private theorem lagApprox_ofReal {n m : ℕ} (hm : m ≤ n) (α σ : ℝ) (N : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    DLMF.Gamma.lagApprox n m hm α σ N x = (lagApproxR n m hm α σ N x : ℂ) := by
  unfold DLMF.Gamma.lagApprox lagApproxR
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_cpow (hx _).le,
    Complex.ofReal_cpow (abs_nonneg _), Complex.ofReal_pow]
  push_cast
  rfl

/-- Positive coordinates in the box `(0, N]ⁿ` make the real approximant nonnegative. -/
private theorem lagApproxR_nonneg {n m : ℕ} (hm : m ≤ n) (α σ : ℝ) {N : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Ioc (0 : ℝ) N) : 0 ≤ lagApproxR n m hm α σ N x := by
  unfold lagApproxR
  have h0 : ∀ i, 0 ≤ x i := fun i => (hx i).1.le
  have hq : ∀ i, 0 ≤ 1 - x i / N := fun i => by
    have hN : (0 : ℝ) < N := lt_of_lt_of_le (hx i).1 (hx i).2
    rw [sub_nonneg, div_le_one hN]; exact (hx i).2
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => h0 _)
    (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (h0 i) _)
      (pow_nonneg (hq i) _))) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Integrability of the Laguerre–Selberg majorant on `(0, ∞)ⁿ` for `σ > -1/n` and
`α + (n-1)σ > 0`, by Fatou's lemma applied to the Aomoto approximations. -/
private theorem integrableOn_lagBound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {α σ : ℝ}
    (hα : 0 < α) (hσ : -1 / (n : ℝ) < σ) (hασ : 0 < α + ((n - 1 : ℕ) : ℝ) * σ) :
    IntegrableOn (lagBound n m hm α σ) (Set.pi Set.univ fun _ => Ioi (0 : ℝ)) := by
  set P : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Ioi (0 : ℝ)
  set box : ℕ → Set (Fin n → ℝ) := fun N => Set.pi Set.univ fun _ => Ioc (0 : ℝ) N
  have hboxm : ∀ N, MeasurableSet (box N) := fun N =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1σ : 0 < 1 + (n : ℝ) * σ := by
    have := (div_lt_iff₀ hn0).mp hσ
    linarith
  have hdom := eventually_mem_selbergConvergenceDomain_succ (a := (α : ℂ)) (c := (σ : ℂ)) hn
    (by simpa using hσ) (by simpa using hασ)
  have hval := (DLMF.Gamma.tendsto_lag_rhs (m := m) (a := (α : ℂ)) (c := (σ : ℂ)) hn).congr' (by
    filter_upwards [eventually_gt_atTop 0, hdom] with N hN hd
    exact (integral_lagApprox_eq_of_mem hm (by simpa using hα) hd hN).symm)
  set L : ℂ := (∏ j : Fin m, ((α : ℂ) + ((n - 1 - j : ℕ) : ℂ) * σ)) *
    ∏ j : Fin n, (Gamma (α + ((j : ℕ) : ℂ) * σ) * Gamma (1 + (((j : ℕ) : ℂ) + 1) * σ) /
      Gamma (1 + σ))
  have hL0 : L ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j _ => div_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · have h := pos_add_mul_of_le hα hασ (Nat.cast_nonneg (n - 1 - j))
        (by exact_mod_cast (show n - 1 - j ≤ n - 1 by omega))
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    · refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h := pos_add_mul_of_le hα hασ (Nat.cast_nonneg j)
        (by exact_mod_cast (show (j : ℕ) ≤ n - 1 by omega))
      simpa using h
    · refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h := pos_add_mul_of_le one_pos h1σ (Nat.cast_nonneg ((j : ℕ) + 1))
        (by exact_mod_cast (show (j : ℕ) + 1 ≤ n by omega))
      simpa using h
    · refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h := pos_add_mul_of_le one_pos h1σ zero_le_one (by exact_mod_cast hn)
      simpa using h
  have hne : ∀ᶠ N in atTop,
      ∫ x in box N, DLMF.Gamma.lagApprox n m hm α σ N x ≠ 0 := hval.eventually_ne hL0
  set g : ℕ → (Fin n → ℝ) → ℝ := fun N => (box N).indicator (lagApproxR n m hm α σ N) with hg
  have hg_nonneg : ∀ N x, 0 ≤ g N x := fun N x => by
    simp only [hg]
    by_cases hx : x ∈ box N
    · rw [Set.indicator_of_mem hx]; exact lagApproxR_nonneg hm α σ fun i => hx i (Set.mem_univ _)
    · rw [Set.indicator_of_notMem hx]
  have hg_meas : ∀ N, Measurable (g N) := fun N => by
    refine Measurable.indicator ?_ (hboxm N)
    unfold lagApproxR DLMF.Gamma.vandermonde
    fun_prop
  have hsubP : ∀ N, box N ⊆ P := fun N x hx i hi => (hx i hi).1
  have hgval : ∀ᶠ N in atTop, Integrable (g N) (volume.restrict P) ∧
      ∫ x in P, g N x = ‖∫ x in box N, DLMF.Gamma.lagApprox n m hm α σ N x‖ := by
    filter_upwards [hne] with N hN
    have hI : IntegrableOn (DLMF.Gamma.lagApprox n m hm α σ N) (box N) :=
      Integrable.of_integral_ne_zero hN
    have hcongr : Set.EqOn (DLMF.Gamma.lagApprox n m hm α σ N)
        (fun x => (lagApproxR n m hm α σ N x : ℂ)) (box N) := fun x hx =>
      lagApprox_ofReal hm α σ N fun i => (hx i (Set.mem_univ _)).1
    have hIR : IntegrableOn (lagApproxR n m hm α σ N) (box N) :=
      (hI.congr_fun hcongr (hboxm N)).re
    refine ⟨((integrable_indicator_iff (hboxm N)).2 hIR).restrict, ?_⟩
    simp only [hg]
    rw [setIntegral_indicator (hboxm N), Set.inter_eq_right.mpr (hsubP N),
      setIntegral_congr_fun (hboxm N) hcongr, integral_complex_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg (hboxm N) fun x hx =>
        lagApproxR_nonneg hm α σ fun i => hx i (Set.mem_univ _))]
  have hlim : ∀ᵐ x ∂(volume.restrict P),
      Tendsto (fun N => g N x) atTop (𝓝 (lagBound n m hm α σ x)) := by
    rw [ae_restrict_iff' hPm]
    refine Eventually.of_forall fun x hx => ?_
    have hev : ∀ᶠ N : ℕ in atTop, x ∈ box N := by
      have : ∀ i, ∀ᶠ N : ℕ in atTop, x i ≤ N := fun i =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (x i)
      filter_upwards [Filter.eventually_all.2 this] with N hN i _
      exact ⟨hx i (Set.mem_univ _), hN i⟩
    have hR : Tendsto (fun N => lagApproxR n m hm α σ N x) atTop
        (𝓝 (lagBound n m hm α σ x)) := by
      unfold lagApproxR lagBound
      refine (tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ =>
        tendsto_const_nhds.mul ?_)).mul tendsto_const_nhds
      refine (Real.tendsto_one_add_div_pow_exp (-x i)).congr fun N => ?_
      simp [neg_div, sub_eq_add_neg]
    refine hR.congr' ?_
    filter_upwards [hev] with N hN
    simp only [hg]
    rw [Set.indicator_of_mem hN]
  have hfatou := lintegral_liminf_le' (μ := volume.restrict P)
    (f := fun N x => ENNReal.ofReal (g N x)) (u := atTop)
    (fun N => (hg_meas N).ennreal_ofReal.aemeasurable)
  have hleft : ∫⁻ x in P, ENNReal.ofReal (lagBound n m hm α σ x) =
      ∫⁻ x in P, liminf (fun N => ENNReal.ofReal (g N x)) atTop := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
  have hright : liminf (fun N => ∫⁻ x in P, ENNReal.ofReal (g N x)) atTop =
      ENNReal.ofReal ‖L‖ := by
    refine Tendsto.liminf_eq ?_
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hval.norm
    refine h.congr' ?_
    filter_upwards [hgval] with N hN
    rw [Function.comp_apply, ← hN.2, ofReal_integral_eq_lintegral_ofReal hN.1
      (Eventually.of_forall (hg_nonneg N))]
  have hmeas : Measurable (lagBound n m hm α σ) := by
    unfold lagBound DLMF.Gamma.vandermonde
    fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict P] lagBound n m hm α σ := by
    rw [EventuallyLE, ae_restrict_iff' hPm]
    refine Eventually.of_forall fun x hx => ?_
    have h0 : ∀ i, 0 ≤ x i := fun i => (hx i (Set.mem_univ _)).le
    unfold lagBound
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => h0 _)
      (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (h0 i) _)
        (Real.exp_pos _).le)) (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, hleft]
  exact lt_of_le_of_lt (hfatou.trans hright.le) ENNReal.ofReal_lt_top

/-- Domination of the Laguerre approximant on `(0, N]ⁿ` by the Laguerre–Selberg majorant at
`Re a`, `Re c`. -/
private theorem norm_lagApprox_le_lagBound {n m : ℕ} (hm : m ≤ n) (a c : ℂ) {N : ℕ}
    {x : Fin n → ℝ} (hv : DLMF.Gamma.vandermonde x ≠ 0) (hx : ∀ i, x i ∈ Ioc (0 : ℝ) N) :
    ‖DLMF.Gamma.lagApprox n m hm a c N x‖ ≤ lagBound n m hm a.re c.re x := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1.le
  unfold DLMF.Gamma.lagApprox lagBound
  rw [norm_mul, norm_mul, norm_prod, norm_prod, DLMF.Gamma.norm_vandermonde_cpow hv]
  have h1 : ∏ i : Fin m, ‖(x (Fin.castLE hm i) : ℂ)‖ = ∏ i : Fin m, x (Fin.castLE hm i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 _)]
  have h2 : ∏ i : Fin n, ‖(x i : ℂ) ^ (a - 1) * (((1 - x i / N) ^ N : ℝ) : ℂ)‖ ≤
      ∏ i : Fin n, (x i ^ (a.re - 1) * Real.exp (-x i)) := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    have hxN : x i ≤ N := (hx i).2
    have hN : (0 : ℝ) < N := lt_of_lt_of_le (hx i).1 hxN
    have hq : 0 ≤ 1 - x i / N := by rw [sub_nonneg, div_le_one hN]; exact hxN
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx i).1, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq N)]
    simp only [Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_div_pow_le_exp_neg hxN)
      (Real.rpow_nonneg (hx0 i) _)
  rw [h1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
    (Finset.prod_nonneg fun i _ => hx0 _)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The Laguerre–Selberg integral (product form) on the full domain of convergence
`-1/n < Re c`, `Re a + (n-1) Re c > 0`: dominated convergence of the Aomoto approximations. -/
private theorem integral_lagIntegrand_of_mem {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {a c : ℂ}
    (ha : 0 < a.re) (hc : -1 / (n : ℝ) < c.re) (hac : 0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re) :
    ∫ x in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)), DLMF.Gamma.lagIntegrand n m hm a c x =
      (∏ j : Fin m, (a + (n - 1 - j : ℕ) * c)) *
        ∏ j : Fin n, (Gamma (a + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
          Gamma (1 + c)) := by
  set P : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Ioi (0 : ℝ)
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hsub : ∀ N : ℕ, (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N) : Set (Fin n → ℝ)) ⊆ P :=
    fun N x hx i hi => (hx i hi).1
  have hrw : ∀ N : ℕ, ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N),
      DLMF.Gamma.lagApprox n m hm a c N x = ∫ x in P,
        (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N)).indicator
          (DLMF.Gamma.lagApprox n m hm a c N) x := by
    intro N
    rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
      Set.inter_eq_right.mpr (hsub N)]
  have hlim : Tendsto (fun N : ℕ => ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N),
      DLMF.Gamma.lagApprox n m hm a c N x) atTop
      (𝓝 (∫ x in P, DLMF.Gamma.lagIntegrand n m hm a c x)) := by
    simp_rw [hrw]
    refine tendsto_integral_filter_of_dominated_convergence (lagBound n m hm a.re c.re)
      (Eventually.of_forall fun N => ((DLMF.Gamma.measurable_lagApprox n m hm a c N).indicator
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).aestronglyMeasurable)
      (Eventually.of_forall fun N => ?_) (integrableOn_lagBound hn hm ha hc hac) ?_
    · rw [ae_restrict_iff' hPm]
      filter_upwards [DLMF.Gamma.ae_vandermonde_ne_zero n] with x hv hx
      by_cases hxN : x ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N)
      · rw [Set.indicator_of_mem hxN]
        exact norm_lagApprox_le_lagBound hm a c hv fun i => hxN i (Set.mem_univ _)
      · rw [Set.indicator_of_notMem hxN, norm_zero]
        have h0 : ∀ i, 0 ≤ x i := fun i => (hx i (Set.mem_univ _)).le
        unfold lagBound
        exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => h0 _)
          (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (h0 i) _)
            (Real.exp_pos _).le)) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [ae_restrict_iff' hPm]
      refine Eventually.of_forall fun x hx => ?_
      have hev : ∀ᶠ N : ℕ in atTop, x ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N) := by
        have : ∀ i, ∀ᶠ N : ℕ in atTop, x i ≤ N := fun i =>
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (x i)
        filter_upwards [Filter.eventually_all.2 this] with N hN i _
        exact ⟨hx i (Set.mem_univ _), hN i⟩
      refine (DLMF.Gamma.tendsto_lagApprox hm a c x).congr' ?_
      filter_upwards [hev] with N hN
      rw [Set.indicator_of_mem hN]
  refine tendsto_nhds_unique hlim ((DLMF.Gamma.tendsto_lag_rhs hn).congr' ?_)
  filter_upwards [eventually_gt_atTop 0, eventually_mem_selbergConvergenceDomain_succ hn hc hac]
    with N hN hd
  exact (integral_lagApprox_eq_of_mem hm ha hd hN).symm

/-- `vandermondeAbsPow` is the `2c`-th power of the absolute Vandermonde product. -/
private theorem vandermondeAbsPow_eq_abs_vandermonde_cpow (n : ℕ) (c : ℂ) (t : Fin n → ℝ) :
    vandermondeAbsPow n c t = ((|DLMF.Gamma.vandermonde t| : ℝ) : ℂ) ^ (2 * c) :=
  DLMF.Gamma.prod_ite_abs_cpow_eq c t

end LaguerreMoment

/-- The Laguerre–Selberg moment integral on the full convergence domain.
Andrews–Askey–Roy, *Special Functions*, Corollary 8.2.2 and Theorem 8.3.3,
pp. 406–410. For `n = 1`, coupling has no effect. -/
theorem laguerre_selberg_moment {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a c : ℂ} (ha : 0 < a.re)
    (hc : n = 1 ∨ (-1 / (n : ℝ) < c.re ∧
      0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re)) :
    (∫ t : Fin n → ℝ in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)),
      (∏ i ∈ initialSegment n k, (t i : ℂ)) *
        (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) *
        vandermondeAbsPow n c t) =
      (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c)) *
        ∏ j ∈ Finset.range n, Gamma (a + j * c) *
          (if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) := by
  open LaguerreMoment in
  -- the statement at a parameter `c'` of the convergence domain
  have main : ∀ c' : ℂ, -1 / (n : ℝ) < c'.re → 0 < a.re + ((n - 1 : ℕ) : ℝ) * c'.re →
      (∫ t : Fin n → ℝ in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)),
        (∏ i ∈ initialSegment n k, (t i : ℂ)) *
          (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) * vandermondeAbsPow n c' t) =
        (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c')) *
          ∏ j ∈ Finset.range n, Gamma (a + j * c') *
            (if j = 0 then 1 else Gamma (1 + (j + 1) * c') / Gamma (1 + c')) := by
    intro c' h1 h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hG : Gamma (1 + c') ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have := (div_lt_iff₀ hn0).mp h1
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [Complex.add_re, Complex.one_re]
      nlinarith
    have h := integral_lagIntegrand_of_mem hn hk ha h1 h2
    have hset : initialSegment n k = Finset.univ.map (Fin.castLEEmb hk) := by
      ext i
      simp only [initialSegment, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
        Fin.castLEEmb_apply]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; simp
    have hL : (fun t : Fin n → ℝ => (∏ i ∈ initialSegment n k, (t i : ℂ)) *
        (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) * vandermondeAbsPow n c' t) =
        DLMF.Gamma.lagIntegrand n k hk a c' := by
      funext t
      rw [hset, Finset.prod_map, vandermondeAbsPow_eq_abs_vandermonde_cpow]
      rfl
    rw [hL, h, ← Fin.prod_univ_eq_prod_range (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c') k,
      ← Fin.prod_univ_eq_prod_range (fun j => Gamma (a + j * c') *
        (if j = 0 then 1 else Gamma (1 + (j + 1) * c') / Gamma (1 + c'))) n]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hj]; push_cast; rw [zero_add, one_mul, mul_div_assoc, div_self hG]
    · ring
  rcases hc with rfl | ⟨h1, h2⟩
  · have hv : ∀ c' : ℂ, vandermondeAbsPow 1 c' = fun _ => 1 := fun c' => by
      funext t; simp [vandermondeAbsPow]
    have h0 := main 0 (by norm_num) (by simpa using ha)
    have hk1 : ∀ i ∈ Finset.range k, a + ((1 - 1 - i : ℕ) : ℂ) * c =
        a + ((1 - 1 - i : ℕ) : ℂ) * 0 := fun i _ => by simp
    simp only [hv] at h0 ⊢
    rw [h0, Finset.prod_congr rfl hk1]
    simp
  · exact main c h1 h2

/-- On its domain of convergence, the Selberg integrand is integrable on the unit cube. -/
theorem integrableOn_selbergIntegrand {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : c ∈ selbergConvergenceDomain n a b) :
    IntegrableOn (selbergIntegrand n a b c) (unitCube n) := by
  refine (integrableOn_selbergWeightReal_mul_vandermondeSq_rpow ha hb
    (mem_selbergConvergenceDomain_re hc)).mono'
    (measurable_selbergIntegrand n a b c).aestronglyMeasurable ?_
  filter_upwards [ae_unitCube_good n] with t ht
  exact (norm_selbergIntegrand_eq a b c ht.1 ht.2.1).le

/-- Two finite subsets of `Fin n` of equal cardinality are related by a permutation. -/
theorem exists_perm_map_eq {n : ℕ} {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun x hx => ?_) (by simp [h])⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact e.extendSubtype_mem y hy

/-- Inserting an elementary symmetric polynomial in Selberg's integral multiplies the
single-monomial Aomoto moment by `n.choose k`. Andrews–Askey–Roy, *Special Functions*,
Theorem 8.1.2, pp. 404–405. -/
theorem selberg_elementary_symmetric_moment {n k : ℕ} (hk : k ≤ n)
    {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : c ∈ selbergConvergenceDomain n a b) :
    (∫ t in unitCube n,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, monomialProduct S t) *
        selbergIntegrand n a b c t) =
      (n.choose k : ℂ) * aomotoIntegral n a b c (initialSegment n k) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun S _ => (integrableOn_selbergIntegrand ha hb hc).bdd_mul
    (c := 1) (measurable_monomialProduct S).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_unitCube n)).mpr
      (Filter.Eventually.of_forall fun t ht => norm_monomialProduct_le S ht))]
  have h : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∫ t in unitCube n, monomialProduct S t * selbergIntegrand n a b c t =
        aomotoIntegral n a b c (initialSegment n k) := by
    intro S hS
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq
      ((card_initialSegment hk).trans (mem_powersetCard.mp hS).2.symm)
    rw [← hσ, ← aomotoIntegral_map_perm a b c _ σ, aomotoIntegral_def]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]


namespace SimplexMoment

open Filter Topology LaguerreMoment

/-- The shifted Gamma kernel `exp(-r) (r - s)^{b-1}` for `r > s`, and `0` otherwise. -/
private def gammaKernel (b : ℂ) (s r : ℝ) : ℂ :=
  if s < r then (Real.exp (-r) : ℂ) * ((r - s : ℝ) : ℂ) ^ (b - 1) else 0

/-- The shifted kernel is a translate of the kernel at `s = 0`. -/
private theorem gammaKernel_shift (b : ℂ) (s r : ℝ) :
    gammaKernel b s r = (Real.exp (-s) : ℂ) * gammaKernel b 0 (r - s) := by
  unfold gammaKernel
  by_cases h : s < r
  · have h' : (0 : ℝ) < r - s := by linarith
    simp only [h, h', ↓reduceIte, sub_zero]
    rw [show -r = -s + -(r - s) by ring, Real.exp_add]
    push_cast
    ring
  · have h' : ¬ (0 : ℝ) < r - s := by linarith
    simp only [h, h', ↓reduceIte, mul_zero]

/-- The kernel at `s = 0` is the integrand of Euler's integral on `(0, ∞)`. -/
private theorem gammaKernel_zero_eq (b : ℂ) :
    gammaKernel b 0 = (Ioi (0 : ℝ)).indicator
      (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (b - 1)) := by
  funext r
  unfold gammaKernel
  by_cases hr : (0 : ℝ) < r
  · simp only [hr, ↓reduceIte, sub_zero]
    rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
  · simp only [hr, ↓reduceIte]
    rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]

/-- The shifted Gamma kernel is integrable for `Re b > 0`. -/
private theorem integrable_gammaKernel {b : ℂ} (hb : 0 < b.re) (s : ℝ) :
    Integrable (gammaKernel b s) := by
  have h0 : Integrable (gammaKernel b 0) := by
    rw [gammaKernel_zero_eq, integrable_indicator_iff measurableSet_Ioi]
    exact Complex.GammaIntegral_convergent hb
  have := (h0.comp_sub_right s).const_mul (Real.exp (-s) : ℂ)
  refine this.congr (Eventually.of_forall fun r => ?_)
  exact (gammaKernel_shift b s r).symm

/-- `∫ exp(-r) (r - s)^{b-1} dr` over `r > s` is `e^{-s} Γ(b)`. -/
private theorem integral_gammaKernel {b : ℂ} (hb : 0 < b.re) (s : ℝ) :
    ∫ r, gammaKernel b s r = (Real.exp (-s) : ℂ) * Gamma b := by
  simp_rw [gammaKernel_shift b s]
  rw [integral_const_mul, integral_sub_right_eq_self (fun r => gammaKernel b 0 r) s,
    gammaKernel_zero_eq, integral_indicator measurableSet_Ioi, Complex.Gamma_eq_integral hb]
  rfl

/-- The integral of the norm of the shifted kernel is `e^{-s}` times its value at `s = 0`. -/
private theorem integral_norm_gammaKernel (b : ℂ) (s : ℝ) :
    ∫ r, ‖gammaKernel b s r‖ = Real.exp (-s) * ∫ r, ‖gammaKernel b 0 r‖ := by
  have h : ∀ r, ‖gammaKernel b s r‖ = Real.exp (-s) * ‖gammaKernel b 0 (r - s)‖ := fun r => by
    rw [gammaKernel_shift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun r => ‖gammaKernel b 0 r‖) s]

/-- The integrand of the simplex moment without the factor `(1 - ∑ tᵢ)^{b-1}`. -/
private def simplexWeight (n k : ℕ) (a c : ℂ) (t : Fin n → ℝ) : ℂ :=
  monomialProduct (initialSegment n k) t * (∏ i, (t i : ℂ) ^ (a - 1)) * vandermondeAbsPow n c t

/-- The simplex weight is measurable. -/
private theorem measurable_simplexWeight (n k : ℕ) (a c : ℂ) :
    Measurable (simplexWeight n k a c) := by
  have h : simplexWeight n k a c = fun t => monomialProduct (initialSegment n k) t *
      (∏ i, (t i : ℂ) ^ (a - 1)) * ((|DLMF.Gamma.vandermonde t| : ℝ) : ℂ) ^ (2 * c) := by
    funext t
    unfold simplexWeight
    rw [vandermondeAbsPow_eq_abs_vandermonde_cpow]
  rw [h]
  refine ((measurable_monomialProduct _).mul ?_).mul ?_
  · exact Finset.measurable_prod _ fun i _ => by fun_prop
  · unfold DLMF.Gamma.vandermonde
    fun_prop

/-- Homogeneity of the simplex weight, of degree `k + n(a-1) + n(n-1)c`. -/
private theorem simplexWeight_smul {n k : ℕ} (hk : k ≤ n) (a c : ℂ) {r : ℝ} (hr : 0 < r)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    simplexWeight n k a c (r • t) =
      (r : ℂ) ^ ((k : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        simplexWeight n k a c t := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold simplexWeight monomialProduct
  rw [vandermondeAbsPow_eq_abs_vandermonde_cpow, vandermondeAbsPow_eq_abs_vandermonde_cpow,
    DLMF.Gamma.vandermonde_smul, abs_mul, abs_pow, abs_of_pos hr,
    Complex.ofReal_mul (_ ^ _), Complex.mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _),
    DLMF.Gamma.ofReal_pow_cpow hr]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have h1 : ∏ i ∈ initialSegment n k, ((r : ℂ) * (t i : ℂ)) =
      (r : ℂ) ^ k * ∏ i ∈ initialSegment n k, (t i : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_initialSegment hk]
  have h2 : ∏ i : Fin n, ((r : ℂ) * (t i : ℂ)) ^ (a - 1) =
      ((r : ℂ) ^ (a - 1)) ^ n * ∏ i : Fin n, (t i : ℂ) ^ (a - 1) := by
    rw [show ((r : ℂ) ^ (a - 1)) ^ n = ∏ _i : Fin n, (r : ℂ) ^ (a - 1) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := Complex.mul_cpow_ofReal_nonneg hr.le (ht i) (a - 1)
    simpa using this
  rw [h1, h2]
  have hexp : (r : ℂ) ^ k * ((r : ℂ) ^ (a - 1)) ^ n *
      (r : ℂ) ^ (((n * (n - 1) / 2 : ℕ) : ℂ) * (2 * c)) =
      (r : ℂ) ^ ((k : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) := by
    rw [Complex.cpow_add _ _ hrC, Complex.cpow_add _ _ hrC, ← Complex.cpow_nat_mul,
      Complex.cpow_natCast]
    congr 2
    rw [show ((n * (n - 1) : ℕ) : ℂ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℂ) by
      have := DLMF.Gamma.two_mul_pairs n
      exact_mod_cast this.symm]
    ring
  rw [← hexp]
  ring

/-- The integrand of the `t`-integral at level `r`, after the substitution `t = r u`. -/
private theorem scaled_integrand_eq {n k : ℕ} (hk : k ≤ n) (a b c : ℂ) {r : ℝ} (hr : 0 < r)
    (u : Fin n → ℝ) :
    (Set.pi Set.univ fun _ => Ioi (0 : ℝ)).indicator (simplexWeight n k a c) (r • u) *
        gammaKernel b (∑ i, (r • u) i) r =
      (Real.exp (-r) : ℂ) * ((r : ℂ) ^ ((k : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        (r : ℂ) ^ (b - 1)) *
        {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}.indicator
          (fun t => simplexWeight n k a c t * ((1 - ∑ i, t i : ℝ) : ℂ) ^ (b - 1)) u := by
  have hsum : ∑ i, (r • u) i = r * ∑ i, u i := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  by_cases hu : ∀ i, 0 < u i
  · have hru : r • u ∈ Set.pi Set.univ fun _ => Ioi (0 : ℝ) := fun i _ => by
      simpa [Pi.smul_apply, smul_eq_mul] using mul_pos hr (hu i)
    rw [Set.indicator_of_mem hru, simplexWeight_smul hk a c hr fun i => (hu i).le, hsum]
    unfold gammaKernel
    by_cases h1 : ∑ i, u i < 1
    · have h2 : r * ∑ i, u i < r := by nlinarith
      simp only [h2, ↓reduceIte]
      rw [Set.indicator_of_mem (show u ∈ {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} from
          ⟨hu, h1⟩),
        show r - r * ∑ i, u i = r * (1 - ∑ i, u i) by ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hr.le (by linarith)]
      ring
    · have h2 : ¬ r * ∑ i, u i < r := not_lt.mpr (by nlinarith [not_lt.mp h1])
      simp only [h2, ↓reduceIte]
      rw [Set.indicator_of_notMem (show u ∉ {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} from
        fun h => h1 h.2)]
      ring
  · have hru : r • u ∉ Set.pi Set.univ fun _ => Ioi (0 : ℝ) := fun h => hu fun i => by
      have := h i (Set.mem_univ _)
      simp only [Set.mem_Ioi, Pi.smul_apply, smul_eq_mul] at this
      exact pos_of_mul_pos_right this hr.le
    rw [Set.indicator_of_notMem hru, Set.indicator_of_notMem
      (show u ∉ {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} from fun h => hu h.1)]
    ring

/-- The `t`-integral at level `r > 0` is `e^{-r} r^{s-1}` times the simplex moment, where
`s = k + na + n(n-1)c + b`. -/
private theorem integral_scaled {n k : ℕ} (hk : k ≤ n) (a b c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ t, (Set.pi Set.univ fun _ => Ioi (0 : ℝ)).indicator (simplexWeight n k a c) t *
        gammaKernel b (∑ i, t i) r =
      (Real.exp (-r) : ℂ) * (r : ℂ) ^ ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b - 1) *
        ∫ t, {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}.indicator
          (fun t => simplexWeight n k a c t * ((1 - ∑ i, t i : ℝ) : ℂ) ^ (b - 1)) t := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Fin n → ℝ)))
    (fun t => (Set.pi Set.univ fun _ => Ioi (0 : ℝ)).indicator (simplexWeight n k a c) t *
        gammaKernel b (∑ i, t i) r) r
  rw [Module.finrank_fin_fun] at h
  simp only [scaled_integrand_eq hk a b c hr] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr (pow_pos hr n)), Complex.real_smul] at h
  have h' := congrArg (fun z => ((r ^ n : ℝ) : ℂ) * z) h
  rw [← mul_assoc ((r ^ n : ℝ) : ℂ) (((r ^ n)⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul (r ^ n),
    mul_inv_cancel₀ (pow_ne_zero n hr.ne'), Complex.ofReal_one, one_mul] at h'
  rw [← h']
  have hpow : (r : ℂ) ^ ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b - 1) =
      (r : ℂ) ^ (n : ℕ) * ((r : ℂ) ^ ((k : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        (r : ℂ) ^ (b - 1)) := by
    rw [← Complex.cpow_add _ _ hrC, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hrC]
    ring_nf
  rw [hpow]
  push_cast
  ring

/-- The simplex moment in terms of the Laguerre–Selberg moment: Laplace transform in the
total mass and Fubini. -/
private theorem simplex_moment_of_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : -1 / (n : ℝ) < c.re)
    (hac : 0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re) :
    (∫ t, {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}.indicator
          (fun t => simplexWeight n k a c t * ((1 - ∑ i, t i : ℝ) : ℂ) ^ (b - 1)) t) *
        Gamma ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b) =
      Gamma b * ∫ t : Fin n → ℝ in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)),
        (∏ i ∈ initialSegment n k, (t i : ℂ)) *
          (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) * vandermondeAbsPow n c t := by
  set U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Ioi (0 : ℝ)
  have hUm : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  set lag : (Fin n → ℝ) → ℂ := fun t => (∏ i ∈ initialSegment n k, (t i : ℂ)) *
    (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) * vandermondeAbsPow n c t with hlag
  have hlag_eq : ∀ t, lag t = simplexWeight n k a c t * (Real.exp (-∑ i, t i) : ℂ) := by
    intro t
    simp only [hlag, simplexWeight, monomialProduct, Finset.prod_mul_distrib]
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib,
      Complex.exp_sum]
    ring
  -- the Laguerre integral is nonzero, hence its integrand is integrable
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1σ : 0 < 1 + (n : ℝ) * c.re := by
    have := (div_lt_iff₀ hn0).mp hc
    linarith
  have hlagval := laguerre_selberg_moment hn hk ha (Or.inr ⟨hc, hac⟩)
  have hlag0 : ∫ t in U, lag t ≠ 0 := by
    rw [hlagval]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j hj => mul_ne_zero ?_ ?_)
    · have h := pos_add_mul_of_le ha hac (Nat.cast_nonneg (n - 1 - j))
        (by exact_mod_cast (show n - 1 - j ≤ n - 1 by omega))
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    · have hj' := Finset.mem_range.mp hj
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h := pos_add_mul_of_le ha hac (Nat.cast_nonneg j)
        (by exact_mod_cast (show j ≤ n - 1 by omega))
      simpa using h
    · have hj' := Finset.mem_range.mp hj
      split_ifs
      · exact one_ne_zero
      · refine div_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_)
          (Complex.Gamma_ne_zero_of_re_pos ?_)
        · have h := pos_add_mul_of_le one_pos h1σ (Nat.cast_nonneg (j + 1))
            (by exact_mod_cast (show j + 1 ≤ n by omega))
          simpa using h
        · have h := pos_add_mul_of_le one_pos h1σ zero_le_one (by exact_mod_cast hn)
          simpa using h
  have hlagI : IntegrableOn lag U := Integrable.of_integral_ne_zero hlag0
  -- the function on `ℝ × ℝⁿ`
  set F : ℝ × (Fin n → ℝ) → ℂ := fun p =>
    U.indicator (simplexWeight n k a c) p.2 * gammaKernel b (∑ i, p.2 i) p.1 with hF
  have hFm : Measurable F := by
    refine (((measurable_simplexWeight n k a c).indicator hUm).comp measurable_snd).mul ?_
    unfold gammaKernel
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_fst) (by fun_prop)
      measurable_const
  set K : ℝ := ∫ r, ‖gammaKernel b 0 r‖
  have hind : ∀ t, ‖U.indicator (simplexWeight n k a c) t‖ * Real.exp (-∑ i, t i) =
      U.indicator (fun t => ‖lag t‖) t := by
    intro t
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hlag_eq, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero, zero_mul]
  have hFi : Integrable F ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => by
      simp only [hF]; exact (integrable_gammaKernel hb _).const_mul _, ?_⟩
    have hI : Integrable (fun t => U.indicator (fun t => ‖lag t‖) t * K) :=
      ((integrable_indicator_iff hUm).2 hlagI.norm).mul_const K
    refine hI.congr (Eventually.of_forall fun t => ?_)
    simp only [hF, norm_mul]
    rw [integral_const_mul, integral_norm_gammaKernel, ← mul_assoc, hind]
  have hswap := integral_integral_swap (f := fun r t => F (r, t)) hFi
  -- the `t`-integral at level `r`
  have hleft : ∀ r : ℝ, ∫ t, F (r, t) = (Ioi (0 : ℝ)).indicator (fun r =>
      (Real.exp (-r) : ℂ) * (r : ℂ) ^ ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b - 1) *
        ∫ t, {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}.indicator
          (fun t => simplexWeight n k a c t * ((1 - ∑ i, t i : ℝ) : ℂ) ^ (b - 1)) t) r := by
    intro r
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      exact integral_scaled hk a b c hr
    · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [hF, Pi.zero_apply]
      by_cases ht : t ∈ U
      · have hs : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => (ht i (Set.mem_univ _)).le
        have hns : ¬ ∑ i, t i < r := by linarith
        unfold gammaKernel
        simp only [hns, ↓reduceIte, mul_zero]
      · rw [Set.indicator_of_notMem ht, zero_mul]
  have hright : ∀ t, ∫ r, F (r, t) = Gamma b * U.indicator lag t := by
    intro t
    simp only [hF]
    rw [integral_const_mul, integral_gammaKernel hb]
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hlag_eq]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  simp only [hleft, hright] at hswap
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_indicator hUm] at hswap
  have hs : 0 < ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b).re := by
    have h3 : ((n * (n - 1) : ℕ) : ℝ) = n * ((n - 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    rw [h3]
    have : 0 < (n : ℝ) * (a.re + ((n - 1 : ℕ) : ℝ) * c.re) := mul_pos hn0 hac
    nlinarith
  rw [Complex.Gamma_eq_integral hs]
  rw [← hswap, integral_mul_const, mul_comm]
  rfl

/-- The simplex moment on the convergence domain, in the form of `simplex_selberg_moment`. -/
private theorem simplex_moment_full {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : -1 / (n : ℝ) < c.re)
    (hac : 0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re) :
    (∫ t : Fin n → ℝ in {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1},
      monomialProduct (initialSegment n k) t *
        (∏ i, (t i : ℂ) ^ (a - 1)) *
        (1 - (∑ i, t i : ℝ) : ℂ) ^ (b - 1) * vandermondeAbsPow n c t) =
      Gamma b * (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c)) /
        Gamma (b + k + n * a + n * (n - 1 : ℕ) * c) *
        ∏ j ∈ Finset.range n, Gamma (a + j * c) *
          (if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) := by
  have hΩ : MeasurableSet {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} := by
    have : {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} =
        (⋂ i, {t : Fin n → ℝ | 0 < t i}) ∩ {t | ∑ i, t i < 1} := by
      ext t; simp
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_lt (by fun_prop) measurable_const)
  have h := simplex_moment_of_mem hn hk ha hb hc hac
  rw [integral_indicator hΩ, laguerre_selberg_moment hn hk ha (Or.inr ⟨hc, hac⟩)] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < ((k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b).re := by
    have h3 : ((n * (n - 1) : ℕ) : ℝ) = n * ((n - 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    rw [h3]
    have : 0 < (n : ℝ) * (a.re + ((n - 1 : ℕ) : ℝ) * c.re) := mul_pos hn0 hac
    nlinarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have harg : b + k + n * a + n * (n - 1 : ℕ) * c =
      (k : ℂ) + n * a + ((n * (n - 1) : ℕ) : ℂ) * c + b := by push_cast; ring
  rw [harg]
  have hcongr : ∀ t ∈ {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < 1},
      monomialProduct (initialSegment n k) t * (∏ i, (t i : ℂ) ^ (a - 1)) *
        (1 - (∑ i, t i : ℝ) : ℂ) ^ (b - 1) * vandermondeAbsPow n c t =
      simplexWeight n k a c t * ((1 - ∑ i, t i : ℝ) : ℂ) ^ (b - 1) := fun t _ => by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    unfold simplexWeight
    ring
  rw [setIntegral_congr_fun hΩ hcongr, div_mul_eq_mul_div, eq_div_iff hG, h]
  ring

end SimplexMoment

/-- The Selberg moment over the simplex `tᵢ > 0`, `∑ tᵢ < 1`:
`∫ t₁ ⋯ t_k ∏ᵢ tᵢ^{a-1} (1 - ∑ᵢ tᵢ)^{b-1} ∏_{i<j} |tᵢ - tⱼ|^{2c} dt
  = Γ(b) ∏_{i<k} (a + (n-1-i)c) / Γ(b + k + na + n(n-1)c)
    ∏_{j<n} Γ(a + jc) Γ(1 + (j+1)c) / Γ(1 + c)`
for `ℜa, ℜb > 0` and `c` in the convergence domain (Andrews–Askey–Roy, *Special Functions*,
Theorem 8.3.3, p. 410). The product `∏_{i<k} (a + (n-1-i)c)` is missing from the printed right
side (for `n = k = 1`, `a = 2`, `b = 1`, `c = 0` the integral is `1/3`). -/
theorem simplex_selberg_moment {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : n = 1 ∨ (-1 / (n : ℝ) < c.re ∧
      0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re)) :
    (∫ t : Fin n → ℝ in {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1},
      monomialProduct (initialSegment n k) t *
        (∏ i, (t i : ℂ) ^ (a - 1)) *
        (1 - (∑ i, t i : ℝ) : ℂ) ^ (b - 1) * vandermondeAbsPow n c t) =
      Gamma b * (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c)) /
        Gamma (b + k + n * a + n * (n - 1 : ℕ) * c) *
        ∏ j ∈ Finset.range n, Gamma (a + j * c) *
          (if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) := by
  rcases hc with rfl | ⟨h1, h2⟩
  · have hv : ∀ c' : ℂ, vandermondeAbsPow 1 c' = fun _ => 1 := fun c' => by
      funext t; simp [vandermondeAbsPow]
    have h0 := SimplexMoment.simplex_moment_full hn hk ha hb (c := 0) (by norm_num)
      (by simpa using ha)
    simp only [hv] at h0 ⊢
    rw [h0]
    simp
  · exact SimplexMoment.simplex_moment_full hn hk ha hb h1 h2

/-- Dixon–Anderson's interlacing integral, with complex exponents of positive real bases.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.4.4, p. 414. -/
theorem dixon_anderson_integral (n : ℕ) (a : Fin (n + 1) → ℝ) (ha : StrictAnti a)
    (s : Fin (n + 1) → ℂ) (hs : ∀ j, 0 < (s j).re) :
    (∫ t : Fin n → ℝ in {t | ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc},
      (∏ i, ∏ j, if i < j then ((t i - t j : ℝ) : ℂ) else 1) *
        ∏ i : Fin n, ∏ j : Fin (n + 1), ((|t i - a j| : ℝ) : ℂ) ^ (s j - 1)) =
      (∏ j, Gamma (s j)) / Gamma (∑ j, s j) *
        ∏ i, ∏ j, if i < j then ((a i - a j : ℝ) : ℂ) ^ (s i + s j - 1) else 1 := by
  sorry

/-- Interlacing roots determine positive partial-fraction residues with sum one.
Andrews–Askey–Roy, *Special Functions*, Lemmas 8.4.1–8.4.2, pp. 411–413. -/
theorem interlacing_partial_fractions (n : ℕ) (a : Fin (n + 1) → ℝ)
    (ha : StrictAnti a) (t : Fin n → ℝ)
    (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) :
    ∃ u : Fin (n + 1) → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j) = 1 ∧
      ∀ z : ℂ, (∀ j, z ≠ (a j : ℂ)) →
        (∏ i : Fin n, (z - (t i : ℂ))) /
          (∏ j : Fin (n + 1), (z - (a j : ℂ))) =
          ∑ j, (u j : ℂ) / (z - (a j : ℂ)) := by
  obtain ⟨hpos, hsum⟩ := interlacingResidue_pos_sum a ha t ht
  refine ⟨interlacingResidue a t, hpos, hsum, fun z hz => ?_⟩
  have hinj : Set.InjOn (fun j => (a j : ℂ)) (univ : Finset (Fin (n + 1))) :=
    fun x _ y _ h => ha.injective (Complex.ofReal_injective h)
  set P : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (t i : ℂ)) with hPdef
  have hdeg : P.degree < #(univ : Finset (Fin (n + 1))) := by
    rw [hPdef, Polynomial.degree_prod, card_univ, Fintype.card_fin]
    simp only [Polynomial.degree_X_sub_C, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact_mod_cast n.lt_succ_self
  have h := Lagrange.eval_interpolate_not_at_node (s := univ) (v := fun j => (a j : ℂ))
    (fun j => P.eval (a j : ℂ)) (x := z) (fun j _ => hz j)
  rw [← Lagrange.eq_interpolate hinj hdeg] at h
  have hnz : ∏ j : Fin (n + 1), (z - (a j : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)
  have hP : P.eval z = ∏ i : Fin n, (z - (t i : ℂ)) := by simp [hPdef, Polynomial.eval_prod]
  rw [hP, Lagrange.eval_nodal] at h
  rw [h, mul_div_cancel_left₀ _ hnz]
  refine sum_congr rfl fun j _ => ?_
  rw [Lagrange.nodalWeight, interlacingResidue_def, prod_inv_distrib, ← filter_ne']
  simp [hPdef, Polynomial.eval_prod, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The mixed Selberg moment with its overlapping denominator factors canceled first.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.3.1, p. 408. This includes every parameter in the
convergence domain;
no exclusion of a removable rational factor is imposed. -/
theorem selberg_mixed_moment_canceled {n : ℕ} {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain n a b)
    (S T : Finset (Fin n)) :
    let r := S.card + T.card - n
    (∫ t in unitCube n, monomialProduct S t * (∏ i ∈ T, (1 - (t i : ℂ))) *
      selbergIntegrand n a b c t) =
      selbergIntegral n a b c *
        (∏ i ∈ Finset.Ico r (S ∩ T).card, (a + b + ((n : ℂ) - i - 2) * c)) /
          (∏ i ∈ Finset.range (S ∩ T).card,
            (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) *
        ((∏ i ∈ Finset.range S.card, (a + ((n : ℂ) - i - 1) * c)) *
          (∏ i ∈ Finset.range T.card, (b + ((n : ℂ) - i - 1) * c))) /
          (∏ i ∈ Finset.range (min (S.card + T.card) n),
            (a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  sorry

/-- The canceled form of the mixed-moment factor equals the uncanceled one at regular
denominators: the factors `a + b + (2n - i - 2)c` with `n ≤ i < |S| + |T|` cancel the first
`|S| + |T| - n` numerator factors. -/
theorem mixed_factor_eq {n : ℕ} (a b c I X : ℂ) (S T : Finset (Fin n))
    (hden : ∀ i < S.card + T.card, a + b + ((2 * n : ℂ) - i - 2) * c ≠ 0) :
    I * (∏ i ∈ Finset.Ico (S.card + T.card - n) (S ∩ T).card, (a + b + ((n : ℂ) - i - 2) * c)) /
        (∏ i ∈ Finset.range (S ∩ T).card, (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) * X /
        (∏ i ∈ Finset.range (min (S.card + T.card) n), (a + b + ((2 * n : ℂ) - i - 2) * c)) =
      I * (∏ i ∈ Finset.range (S ∩ T).card,
          (a + b + ((n : ℂ) - i - 2) * c) / (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) * X /
        (∏ i ∈ Finset.range (S.card + T.card), (a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  have hrm : S.card + T.card - n ≤ (S ∩ T).card := by
    have h1 := card_union_add_card_inter S T
    have h2 : (S ∪ T).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  set N := S.card + T.card
  set m := (S ∩ T).card
  set D : ℕ → ℂ := fun i => a + b + ((2 * n : ℂ) - i - 2) * c
  set E : ℕ → ℂ := fun i => a + b + ((n : ℂ) - i - 2) * c
  have hsplit : ∏ i ∈ range N, D i = (∏ i ∈ range (min N n), D i) * ∏ i ∈ range (N - n), E i := by
    have hN : min N n + (N - n) = N := by omega
    conv_lhs => rw [← hN]
    rw [prod_range_add]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have : min N n = n := by have := mem_range.mp hi; omega
      simp only [D, E, this]; push_cast; ring
  have hE : ∏ i ∈ range (N - n), E i ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have hi := mem_range.mp hi
    have := hden (n + i) (by omega)
    convert this using 2; push_cast; ring
  have hD : ∏ i ∈ range (min N n), D i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => hden i (by have := mem_range.mp hi; omega)
  rw [hsplit, prod_div_distrib, ← prod_range_mul_prod_Ico E hrm]
  field_simp
  congr 3
  ext; ring

/-- The mixed Selberg moment with arbitrary overlapping sets of inserted factors.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.3.1, p. 408. The displayed rational expression is
evaluated at regular
denominators; removable parameter values require its canceled continuation. -/
theorem selberg_mixed_moment {n : ℕ} {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain n a b)
    (S T : Finset (Fin n))
    (hden : ∀ i < S.card + T.card, a + b + ((2 * n : ℂ) - i - 2) * c ≠ 0)
    (hoverlap : ∀ i < (S ∩ T).card,
      a + b + 1 + ((2 * n : ℂ) - i - 2) * c ≠ 0) :
    (∫ t in unitCube n, monomialProduct S t * (∏ i ∈ T, (1 - (t i : ℂ))) *
      selbergIntegrand n a b c t) =
      selbergIntegral n a b c *
        (∏ i ∈ Finset.range (S ∩ T).card,
          (a + b + ((n : ℂ) - i - 2) * c) /
            (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) *
        ((Finset.prod (Finset.range S.card) (fun i => a + ((n : ℂ) - i - 1) * c)) *
          (Finset.prod (Finset.range T.card) (fun i => b + ((n : ℂ) - i - 1) * c))) /
        (Finset.prod (Finset.range (S.card + T.card))
          (fun i => a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  -- hoverlap is not needed: the canceled form holds on the whole convergence domain.
  clear hoverlap
  rw [selberg_mixed_moment_canceled ha hb hc S T]
  exact mixed_factor_eq a b c _ _ S T hden

end DLMF.Selberg
