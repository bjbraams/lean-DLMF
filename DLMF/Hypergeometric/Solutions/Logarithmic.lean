/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Solutions.Equation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.Hypergeometric.Solutions.LogarithmicOperator

/-!
# Logarithmic solutions of the Gauss equation (DLMF 15.10.8–15.10.10)

Logarithmic fundamental solutions at a positive integral denominator parameter, with generic,
one or two terminating numerator parameters.

## Main results

* `logarithmic_second_fundamental`: the logarithmic second solution at `0` for `c = n` a positive
  integer, DLMF 15.10.8.
* `logarithmic_second_terminating_fundamental`: the same for `a = -m` terminating, DLMF 15.10.9.
* `logarithmic_second_both_terminating_fundamental`: the same for `a = -m`, `b = -l` with
  `l ≤ m`, DLMF 15.10.10.

The Gauss operator on logarithmic series lives in
`DLMF.Hypergeometric.Solutions.LogarithmicOperator`.
-/

public section

open Complex Filter

open scoped Real Topology

noncomputable section

namespace DLMF.Hypergeometric

/-! ### Logarithmic solutions for integral `c` (DLMF 15.10.8–10) -/

section LogSolutions

open FormalMultilinearSeries
open scoped ENNReal

/-- Coefficients eventually of polynomial growth relative to a Gauss series give radius at
least one. -/
theorem one_le_radius_of_le_gaussHypergeometricCoeff {h : ℕ → ℂ} (a b c : ℂ) {C : ℝ} (N : ℕ)
    (hC : ∀ k, N ≤ k → ‖h k‖ ≤ C * (k + 1) * ‖gaussHypergeometricCoeff a b c k‖) :
    1 ≤ (ofScalars ℂ h).radius := by
  refine one_le_radius_ofScalars fun r hr0 hr1 => ?_
  set r' : ℝ := (1 + r) / 2 with hr'
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have hr'1 : r' < 1 := by rw [hr']; linarith
  have hsum := summable_norm_gaussHypergeometricCoeff_mul_pow a b c (z := (r' : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0]; exact hr'1)
  set M := ∑' k, ‖gaussHypergeometricCoeff a b c k * (r' : ℂ) ^ k‖
  have hM : ∀ k, ‖gaussHypergeometricCoeff a b c k‖ * r' ^ k ≤ M := by
    intro k
    have := hsum.le_tsum k (fun j _ => norm_nonneg _)
    rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0] at this
  set q := r / r' with hq
  have hq0 : 0 ≤ q := div_nonneg hr0 hr'0.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hr'0, hr']; linarith
  have hgeom : Summable fun k : ℕ => ((k : ℝ) + 1) * q ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have h2 := summable_geometric_of_lt_one hq0 hq1
    refine (h1.add h2).congr fun k => ?_
    simp
    ring
  have hgeom' := (summable_nat_add_iff N).mpr hgeom
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((hgeom'.mul_left (|C| * M)))
  have hk := hC (k + N) (by omega)
  have hrk : r ^ (k + N) = q ^ (k + N) * r' ^ (k + N) := by
    rw [hq, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr'0.ne')]
  rw [hrk]
  push_cast at hk ⊢
  calc ‖h (k + N)‖ * (q ^ (k + N) * r' ^ (k + N))
      ≤ C * ((k : ℝ) + N + 1) * ‖gaussHypergeometricCoeff a b c (k + N)‖ *
          (q ^ (k + N) * r' ^ (k + N)) := by
        gcongr
    _ = C * ((k : ℝ) + N + 1) * q ^ (k + N) *
        (‖gaussHypergeometricCoeff a b c (k + N)‖ * r' ^ (k + N)) := by
        ring
    _ ≤ |C| * ((k : ℝ) + N + 1) * q ^ (k + N) * M := by
        calc C * ((k : ℝ) + N + 1) * q ^ (k + N) *
               (‖gaussHypergeometricCoeff a b c (k + N)‖ * r' ^ (k + N))
            ≤ |C| * ((k : ℝ) + N + 1) * q ^ (k + N) *
                (‖gaussHypergeometricCoeff a b c (k + N)‖ * r' ^ (k + N)) := by
              gcongr; exact le_abs_self C
          _ ≤ |C| * ((k : ℝ) + N + 1) * q ^ (k + N) * M := by gcongr; exact hM _
    _ = |C| * M * (((k : ℝ) + N + 1) * q ^ (k + N)) := by ring

/-- Linear growth of `ψ(x + k)`. -/
theorem exists_norm_digamma_add_nat_le {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖digamma (x + k)‖ ≤ C * (k + 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖x‖ + 1 ≤ N := exists_nat_ge _
  set M : ℝ := 1 + ∑ j ∈ Finset.range N, ‖(x + j)⁻¹‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ j : ℕ, ‖(x + j)⁻¹‖ ≤ M := by
    intro j
    rcases Nat.lt_or_ge j N with hj | hj
    · have := Finset.single_le_sum (f := fun j : ℕ => ‖(x + j)⁻¹‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hj)
      linarith
    · have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
      have h1 : 1 ≤ ‖x + j‖ := by
        have := norm_sub_norm_le ((j : ℂ)) (-x)
        rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at this
        linarith
      rw [norm_inv]
      have := inv_le_one_of_one_le₀ h1
      have : 0 ≤ ∑ j ∈ Finset.range N, ‖(x + j)⁻¹‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  refine ⟨‖digamma x‖ + M, fun k => ?_⟩
  rw [digamma_apply_add_nat hx k]
  calc ‖digamma x + ∑ j ∈ Finset.range k, (x + j)⁻¹‖
      ≤ ‖digamma x‖ + ∑ j ∈ Finset.range k, ‖(x + j)⁻¹‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖digamma x‖ + k * M := by
        gcongr
        calc ∑ j ∈ Finset.range k, ‖(x + j)⁻¹‖ ≤ ∑ _j ∈ Finset.range k, M :=
              Finset.sum_le_sum fun j _ => hb j
          _ = k * M := by simp
    _ ≤ (‖digamma x‖ + M) * (k + 1) := by
        have : 0 ≤ ‖digamma x‖ := norm_nonneg _
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

/-- A complex number that is not an integer is not a nonpositive integer. -/
theorem not_neg_nat_of_not_int {c : ℂ} (hc : ∀ k : ℤ, c ≠ (k : ℂ)) : ∀ k : ℕ, c ≠ -(k : ℂ) := by
  intro k h
  exact hc (-(k : ℤ)) (by rw [h]; push_cast; ring)

/-- A positive natural number is not a nonpositive integer. -/
theorem natCast_not_neg_nat {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, (n : ℂ) ≠ -(k : ℂ) := by
  intro k hk
  have := congrArg re hk
  simp at this
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]

/-- The power series part is analytic on the unit disk, given a radius bound. -/
theorem hasFPowerSeriesOnBall_ofScalars_sum {h : ℕ → ℂ} (hr : 1 ≤ (ofScalars ℂ h).radius) :
    HasFPowerSeriesOnBall (ofScalars ℂ h).sum (ofScalars ℂ h) 0 1 :=
  ((ofScalars ℂ h).hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hr)).mono one_pos hr

/-- The logarithmic second solution at `0` for `c = n` a positive integer, DLMF 15.10.8: for `a` and
`b` not integers, `‖z‖ < 1` off the cut `(-∞, 0]`, `logarithmicSecond a b n` solves the Gauss
equation and its Wronskian with `₂F₁(a, b; n; ·)` does not vanish. -/
@[dlmf 15.10.E8]
theorem logarithmic_second_fundamental
    {a b : ℂ}
    (n : ℕ)
    (hn : 0 < n)
    (ha : ∀ k : ℤ, a ≠
    (k : ℂ))
    (hb : ∀ k : ℤ, b ≠
    (k : ℂ))
    {z : ℂ}
    (hz : ‖z‖ < 1)
    (hs : z ∈ slitPlane) :
    gaussOperator a b n (logarithmicSecond a b n) z = 0 ∧
      ODE.wronskian (₂F₁ a b (n : ℂ)) (logarithmicSecond a b n) z ≠ 0 := by
  have ha' := not_neg_nat_of_not_int ha
  have hb' := not_neg_nat_of_not_int hb
  have hnc := natCast_not_neg_nat hn
  have h1c : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m => by
    simpa using natCast_not_neg_nat (n := 1) one_pos m
  set δ : ℕ → ℂ := fun k => digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)
    with hδ
  set h : ℕ → ℂ := fun k => gaussHypergeometricCoeff a b n k * δ k with hh
  obtain ⟨Ca, hCa⟩ := exists_norm_digamma_add_nat_le ha'
  obtain ⟨Cb, hCb⟩ := exists_norm_digamma_add_nat_le hb'
  obtain ⟨C1, hC1⟩ := exists_norm_digamma_add_nat_le h1c
  obtain ⟨Cn, hCn⟩ := exists_norm_digamma_add_nat_le hnc
  have hr : 1 ≤ (ofScalars ℂ h).radius := by
    refine one_le_radius_of_le_gaussHypergeometricCoeff a b n (C := Ca + Cb + C1 + Cn)
        0 fun k _ => ?_
    simp only [hh, hδ, norm_mul]
    have : ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)‖ ≤
        (Ca + Cb + C1 + Cn) * (k + 1) := by
      calc ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)‖
          ≤ ‖digamma (a + k) + digamma (b + k) - digamma (1 + k)‖ + ‖digamma (n + k)‖ :=
            norm_sub_le _ _
        _ ≤ ‖digamma (a + k) + digamma (b + k)‖ + ‖digamma (1 + k)‖ + ‖digamma (n + k)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖digamma (a + k)‖ + ‖digamma (b + k)‖ + ‖digamma (1 + k)‖ + ‖digamma (n + k)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ Ca * (k + 1) + Cb * (k + 1) + C1 * (k + 1) + Cn * (k + 1) := by
            gcongr
            · exact hCa k
            · exact hCb k
            · exact hC1 k
            · exact hCn k
        _ = _ := by ring
    calc ‖gaussHypergeometricCoeff a b n k‖ * ‖digamma (a + k) + digamma (b + k) - digamma (1 + k) -
          digamma (n + k)‖ ≤ ‖gaussHypergeometricCoeff a b n k‖ *
              ((Ca + Cb + C1 + Cn) * (k + 1)) := by
          gcongr
      _ = _ := by ring
  have hH := hasFPowerSeriesOnBall_ofScalars_sum hr
  set H := (ofScalars ℂ h).sum with hHdef
  have hrec : ∀ k : ℕ, (k + 1) * (n + k) * h (k + 1) - (k + a) * (k + b) * h k +
      2 * (k + 1) * gaussHypergeometricCoeff a b n (k + 1) - (2 * k + a + b) *
          gaussHypergeometricCoeff a b n k +
      (n - 1) * gaussHypergeometricCoeff a b n (k + 1) = 0 := by
    intro k
    have hrec0 := gaussHypergeometricCoeff_recurrence (a := a) (b := b) hnc k
    have hk : ∀ x : ℂ, (∀ m : ℕ, x ≠ -(m : ℂ)) →
        digamma (x + ((k + 1 : ℕ) : ℂ)) = digamma (x + k) + (x + k)⁻¹ := by
      intro x hx
      rw [show x + ((k + 1 : ℕ) : ℂ) = (x + k) + 1 by push_cast; ring]
      exact digamma_apply_add_one _ (not_neg_nat_add_nat hx k)
    have hne : ∀ x : ℂ, (∀ m : ℕ, x ≠ -(m : ℂ)) → (x + k) * (x + k)⁻¹ = 1 := fun x hx =>
      mul_inv_cancel₀ (by simpa using not_neg_nat_add_nat hx k 0)
    simp only [hh, hδ]
    rw [hk a ha', hk b hb', hk 1 h1c, hk n hnc]
    linear_combination (digamma (a + k) + digamma (b + k) - digamma (1 + k) - digamma (n + k) +
        (a + k)⁻¹ + (b + k)⁻¹) * hrec0 +
      (b + k) * gaussHypergeometricCoeff a b n k * hne a ha' + (a + k) *
          gaussHypergeometricCoeff a b n k * hne b hb' -
      (n + k) * gaussHypergeometricCoeff a b n (k + 1) * hne 1 h1c -
      (k + 1) * gaussHypergeometricCoeff a b n (k + 1) * hne n hnc
  have hpa : pochhammer (1 - a) (n - 1) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat
    (fun k hk => ha (k + 1) (by push_cast; linear_combination -hk)) _
  have hpb : pochhammer (1 - b) (n - 1) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat
    (fun k hk => hb (k + 1) (by push_cast; linear_combination -hk)) _
  have hev : logarithmicSecond a b n =ᶠ[𝓝 z]
      fun v => ₂F₁ a b (n : ℂ) v * log v - logSing a b n v + H v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
      with v hv
    have hv' : v ∈ Metric.eball (0 : ℂ) 1 := mem_eball_one_of_norm_lt_one (by simpa using hv)
    rw [logarithmicSecond, ← (hH.hasSum_mul_pow hv').tsum_eq]
    congr 1
    refine tsum_congr fun k => ?_
    simp only [hh, hδ]
    ring
  refine ⟨?_, ?_⟩
  · rw [gaussOperator_congr hev]
    exact gaussOperator_logSolution hn hpa hpb hH hrec hz hs
  · rw [solutionWronskian_congr hev]
    exact wronskian_logSolution_ne_zero hn hpa hpb hH hrec hz hs

/-- For a positive integer `n`, `k! ≤ ‖(n)ₖ‖`. -/
theorem factorial_le_norm_pochhammer_natCast {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k.factorial : ℝ) ≤ ‖pochhammer (n : ℂ) k‖ :=
  factorial_le_norm_ascPochhammer_eval (by simp; exact_mod_cast hn) k

/-- `ψ(1 + p - (k+1)) = ψ(1 + p - k) - (p - k)⁻¹` for `k < p`. -/
theorem digamma_one_add_sub_succ {p k : ℕ} (hk : k < p) :
    digamma (1 + p - ((k + 1 : ℕ) : ℂ)) = digamma (1 + p - k) - ((p : ℂ) - k)⁻¹ ∧
      ((p : ℂ) - k) * ((p : ℂ) - k)⁻¹ = 1 := by
  have hxpos : ∀ j : ℕ, ((p - k - 1 : ℕ) : ℂ) + 1 ≠ -(j : ℂ) := by
    intro j hj
    have := congrArg re hj
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg (p - k - 1) : (0 : ℝ) ≤ _)]
  have hmk : ((p - k - 1 : ℕ) : ℂ) + 1 = (p : ℂ) - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨?_, mul_inv_cancel₀ (by rw [← hmk]; simpa using hxpos 0)⟩
  rw [show (1 : ℂ) + p - ((k + 1 : ℕ) : ℂ) = ((p - k - 1 : ℕ) : ℂ) + 1 by rw [hmk]; push_cast; ring,
    show (1 : ℂ) + p - k = ((p - k - 1 : ℕ) : ℂ) + 1 + 1 by rw [hmk]; ring,
    digamma_apply_add_one _ hxpos, hmk]
  ring

/-- The coefficients of the power-series part of the logarithmic solution 15.10.9 with
`a = -m`, `c = n`: `(-m)ₖ (b)ₖ/((n)ₖ k!) (ψ(1+m-k) + ψ(b+k) - ψ(1+k) - ψ(n+k))` for `k ≤ m`
and `(-1)^m m! (k-m-1)! (b)ₖ/((n)ₖ k!)` for `k > m`. -/
private def terminatingLogCoeff (b : ℂ) (m n k : ℕ) : ℂ :=
  if k ≤ m then gaussHypergeometricCoeff (-(m : ℂ)) b n k *
    (digamma (1 + m - k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)) else
    (-1) ^ m * (m.factorial : ℂ) * ((k - m - 1).factorial : ℂ) * pochhammer b k /
      (pochhammer n k * (k.factorial : ℂ))

/-- The coefficients `terminatingLogCoeff` give a power series of radius at least one. -/
private theorem one_le_radius_terminatingLogCoeff (b : ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    1 ≤ (ofScalars ℂ (terminatingLogCoeff b m n)).radius := by
  refine one_le_radius_of_le_gaussHypergeometricCoeff b 1 1 (C := m.factorial)
      (m + 1) fun k hk => ?_
  have hkm : ¬ k ≤ m := by omega
  simp only [terminatingLogCoeff, ite_eq_right_iff.mpr (fun h => absurd h hkm)]
  have hfk : (0 : ℝ) < k.factorial := by positivity
  have hpn := factorial_le_norm_pochhammer_natCast hn k
  have hkf : (((k - m - 1).factorial : ℕ) : ℝ) ≤ k.factorial :=
    by exact_mod_cast Nat.factorial_le (by omega)
  rw [gaussHypergeometricCoeff_self_right]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have hQ : (0 : ℝ) < ‖pochhammer (n : ℂ) k‖ := lt_of_lt_of_le hfk hpn
  rw [div_le_iff₀ (mul_pos hQ hfk)]
  have e : (m.factorial : ℝ) * (k + 1) * (‖pochhammer b k‖ / k.factorial) *
      (‖pochhammer (n : ℂ) k‖ * k.factorial)
      = m.factorial * ‖pochhammer b k‖ * ((k + 1) * ‖pochhammer (n : ℂ) k‖) := by
    field_simp
  rw [e]
  have h1 : (k.factorial : ℝ) ≤ (k + 1) * ‖pochhammer (n : ℂ) k‖ := by
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (0 : ℝ) ≤ m.factorial * ‖pochhammer b k‖ := by positivity
  calc (m.factorial : ℝ) * ((k - m - 1).factorial : ℝ) * ‖pochhammer b k‖
      ≤ m.factorial * k.factorial * ‖pochhammer b k‖ := by gcongr
    _ = m.factorial * ‖pochhammer b k‖ * k.factorial := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2

/-- The recurrence for `terminatingLogCoeff` in the finite range `k < m`, from the shifts of
the digamma values. -/
private theorem terminatingLogCoeff_recurrence_of_lt {b : ℂ} {m n k : ℕ} (hn : 0 < n)
    (hb' : ∀ j : ℕ, b ≠ -(j : ℂ)) (hkm : k < m) :
    (k + 1) * (n + k) * terminatingLogCoeff b m n (k + 1) -
      (k + -(m : ℂ)) * (k + b) * terminatingLogCoeff b m n k +
      2 * (k + 1) * gaussHypergeometricCoeff (-(m : ℂ)) b n (k + 1) -
      (2 * k + -(m : ℂ) + b) * gaussHypergeometricCoeff (-(m : ℂ)) b n k +
      (n - 1) * gaussHypergeometricCoeff (-(m : ℂ)) b n (k + 1) = 0 := by
  have hnc := natCast_not_neg_nat hn
  have h1c : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m => by
    simpa using natCast_not_neg_nat (n := 1) one_pos m
  have hrec0 := gaussHypergeometricCoeff_recurrence (a := -(m : ℂ)) (b := b) hnc k
  set f := gaussHypergeometricCoeff (-(m : ℂ)) b n
  have hk1 : k + 1 ≤ m := hkm
  simp only [terminatingLogCoeff, ite_eq_left_iff.mpr (fun h => absurd hk1 h),
    ite_eq_left_iff.mpr (fun h => absurd hkm.le h)]
  have hshift : ∀ x : ℂ, (∀ j : ℕ, x ≠ -(j : ℂ)) →
      digamma (x + ((k + 1 : ℕ) : ℂ)) = digamma (x + k) + (x + k)⁻¹ := by
    intro x hx
    rw [show x + ((k + 1 : ℕ) : ℂ) = (x + k) + 1 by push_cast; ring]
    exact digamma_apply_add_one _ (not_neg_nat_add_nat hx k)
  have hne : ∀ x : ℂ, (∀ j : ℕ, x ≠ -(j : ℂ)) → (x + k) * (x + k)⁻¹ = 1 := fun x hx =>
    mul_inv_cancel₀ (by simpa using not_neg_nat_add_nat hx k 0)
  obtain ⟨hdm, hx⟩ := digamma_one_add_sub_succ hkm
  rw [hshift b hb', hshift 1 h1c, hshift n hnc, hdm]
  linear_combination (digamma (1 + m - k) + digamma (b + k) - digamma (1 + k) -
      digamma (n + k) -
      ((m : ℂ) - k)⁻¹ + (b + k)⁻¹) * hrec0 +
    (b + k) * f k * hx + (-(m : ℂ) + k) * f k * hne b hb' -
    (n + k) * f (k + 1) * hne 1 h1c - (k + 1) * f (k + 1) * hne n hnc

/-- The three-term recurrence satisfied by `terminatingLogCoeff`, as required by
`gaussOperator_logSolution`. -/
private theorem terminatingLogCoeff_recurrence {b : ℂ} {m n : ℕ} (hn : 0 < n)
    (hb' : ∀ j : ℕ, b ≠ -(j : ℂ)) (k : ℕ) :
    (k + 1) * (n + k) * terminatingLogCoeff b m n (k + 1) -
      (k + -(m : ℂ)) * (k + b) * terminatingLogCoeff b m n k +
      2 * (k + 1) * gaussHypergeometricCoeff (-(m : ℂ)) b n (k + 1) -
      (2 * k + -(m : ℂ) + b) * gaussHypergeometricCoeff (-(m : ℂ)) b n k +
      (n - 1) * gaussHypergeometricCoeff (-(m : ℂ)) b n (k + 1) = 0 := by
  have hnc := natCast_not_neg_nat hn
  have hf0 : ∀ k, m < k → gaussHypergeometricCoeff (-(m : ℂ)) b n k = 0 := fun k hk => by
    simp only [gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hk, zero_mul, zero_div]
  rcases Nat.lt_trichotomy k m with hkm | rfl | hkm
  · exact terminatingLogCoeff_recurrence_of_lt hn hb' hkm
  · -- the transition `k = m`
    simp only [terminatingLogCoeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
        ite_eq_right_iff.mpr (fun h => absurd h (by omega : ¬ k + 1 ≤ k)),
      hf0 (k + 1) (by omega), show k + 1 - k - 1 = 0 by omega, Nat.factorial_zero]
    have hfm : gaussHypergeometricCoeff (-(k : ℂ)) b n k =
        (-1) ^ k * pochhammer b k / pochhammer (n : ℂ) k := by
      rw [gaussHypergeometricCoeff_neg_nat, Nat.choose_self]; simp
    rw [hfm, pochhammer_succ b k, pochhammer_succ (n : ℂ) k, Nat.factorial_succ]
    have hpn : pochhammer (n : ℂ) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hnc k
    have hnk : (n : ℂ) + k ≠ 0 := by simpa using not_neg_nat_add_nat hnc k 0
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    push_cast
    field_simp
    ring
  · -- both coefficients come from the series part
    have hk1 : ¬ k + 1 ≤ m := by omega
    have hk : ¬ k ≤ m := by omega
    simp only [terminatingLogCoeff, ite_eq_right_iff.mpr (fun h => absurd h hk1),
      ite_eq_right_iff.mpr (fun h => absurd h hk), hf0 k hkm, hf0 (k + 1) (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - m - 1, by omega⟩
    rw [show m + 1 + j + 1 - m - 1 = j + 1 by omega, show m + 1 + j - m - 1 = j by omega,
      pochhammer_succ b, pochhammer_succ (n : ℂ), Nat.factorial_succ (m + 1 + j),
          Nat.factorial_succ j]
    have hpn : pochhammer (n : ℂ) (m + 1 + j) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hnc _
    have hnk : (n : ℂ) + ((m + 1 + j : ℕ) : ℂ) ≠ 0 := by
      simpa using not_neg_nat_add_nat hnc (m + 1 + j) 0
    have hkf : ((m + 1 + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((m + 1 + j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hnk h2 ⊢
    field_simp
    ring

/-- Near a point of the unit disk, `logarithmicSecondTerminating` is the logarithmic series
`₂F₁ · log - logSing + H` with power-series part `H` of coefficients `terminatingLogCoeff`. -/
private theorem logarithmicSecondTerminating_eventuallyEq {b : ℂ} {m n : ℕ} {H : ℂ → ℂ}
    (hH : HasFPowerSeriesOnBall H (ofScalars ℂ (terminatingLogCoeff b m n)) 0 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    logarithmicSecondTerminating b m n =ᶠ[𝓝 z]
      fun v => ₂F₁ (-(m : ℂ)) b (n : ℂ) v * log v - logSing (-(m : ℂ)) b n v + H v := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
    with v hv
  have hv' : v ∈ Metric.eball (0 : ℂ) 1 := mem_eball_one_of_norm_lt_one (by simpa using hv)
  have hsum := hH.hasSum_mul_pow hv'
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (m + 1)]
  have hS : logSing (-(m : ℂ)) b n v = ∑ j ∈ Finset.range (n - 1),
      ((n - 1).factorial : ℂ) * (j.factorial : ℂ) /
        (((n - j - 2).factorial : ℂ) * pochhammer (m + 1) (j + 1) * pochhammer (1 - b) (j + 1)) *
          ((-v)⁻¹) ^ (j + 1) := by
    simp only [logSing, show (1 : ℂ) - -(m : ℂ) = m + 1 by ring]
  have hP : ∑ k ∈ Finset.range (m + 1), terminatingLogCoeff b m n k * v ^ k =
      ∑ k ∈ Finset.range (m + 1), gaussHypergeometricCoeff (-m) b n k * v ^ k *
        (digamma (1 + m - k) + digamma (b + k) - digamma (1 + k) - digamma (n + k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [terminatingLogCoeff, ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_iff.mp hk) h)]
    ring
  have hT : ∑' j : ℕ, terminatingLogCoeff b m n (j + (m + 1)) * v ^ (j + (m + 1)) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * ∑' j : ℕ,
        (j.factorial : ℂ) * pochhammer b (m + 1 + j) /
          (pochhammer n (m + 1 + j) * ((m + 1 + j).factorial : ℂ)) * v ^ (m + 1 + j) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [show j + (m + 1) = m + 1 + j by omega]
    simp only [terminatingLogCoeff,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega : ¬ m + 1 + j ≤ m)),
      show m + 1 + j - m - 1 = j by omega]
    ring
  rw [logarithmicSecondTerminating, hS, hP, hT]
  ring

/-- The logarithmic second solution at `0` for `c = n` a positive integer and `a = -m`,
DLMF 15.10.9: for `b` not an integer, `‖z‖ < 1` off the cut `(-∞, 0]`,
`logarithmicSecondTerminating b m n` solves the Gauss equation and its Wronskian with
`₂F₁(-m, b; n; ·)` does not vanish. -/
@[dlmf 15.10.E9]
theorem logarithmic_second_terminating_fundamental
    {b : ℂ}
    (m n : ℕ)
    (hn : 0 < n)
    (hb : ∀ k : ℤ, b ≠
    (k : ℂ))
    {z : ℂ}
    (hz : ‖z‖ < 1)
    (hs : z ∈ slitPlane) :
    gaussOperator (-m) b n (logarithmicSecondTerminating b m n) z = 0 ∧
      ODE.wronskian (₂F₁ (-m : ℂ) b (n : ℂ)) (logarithmicSecondTerminating b m n) z ≠ 0 := by
  have hb' := not_neg_nat_of_not_int hb
  have hH := hasFPowerSeriesOnBall_ofScalars_sum (one_le_radius_terminatingLogCoeff b m hn)
  have hrec := terminatingLogCoeff_recurrence (m := m) hn hb'
  have hpa : pochhammer (1 - -(m : ℂ)) (n - 1) ≠ 0 := by
    refine pochhammer_ne_zero_of_not_neg_nat (fun k hk => ?_) _
    have := congrArg re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpb : pochhammer (1 - b) (n - 1) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat
    (fun k hk => hb (k + 1) (by push_cast; linear_combination -hk)) _
  have hev := logarithmicSecondTerminating_eventuallyEq hH hz
  refine ⟨?_, ?_⟩
  · rw [gaussOperator_congr hev]
    exact gaussOperator_logSolution hn hpa hpb hH hrec hz hs
  · rw [solutionWronskian_congr hev]
    exact wronskian_logSolution_ne_zero hn hpa hpb hH hrec hz hs

/-- The logarithmic second solution at `0` for `c = n` a positive integer and `a = -m`, `b = -l`
with `l ≤ m`, DLMF 15.10.10: for `‖z‖ < 1` off the cut `(-∞, 0]`,
`logarithmicSecondBothTerminating m l n` solves the Gauss equation and its Wronskian with
`₂F₁(-m, -l; n; ·)` does not vanish. -/
@[dlmf 15.10.E10]
theorem logarithmic_second_both_terminating_fundamental
    (m l n : ℕ)
    (hn : 0 < n)
    (hl : l ≤ m)
    {z : ℂ}
    (hz : ‖z‖ < 1)
    (hs : z ∈ slitPlane) :
    gaussOperator (-m) (-l) n (logarithmicSecondBothTerminating m l n) z = 0 ∧
      ODE.wronskian (₂F₁ (-m : ℂ) (-l : ℂ) (n : ℂ))
          (logarithmicSecondBothTerminating m l n) z ≠ 0 := by
  have hnc := natCast_not_neg_nat hn
  have h1c : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m => by
    simpa using natCast_not_neg_nat (n := 1) one_pos m
  set f : ℕ → ℂ := gaussHypergeometricCoeff (-(m : ℂ)) (-(l : ℂ)) n with hf
  set δ : ℕ → ℂ := fun k => digamma (1 + m - k) + digamma (1 + l - k) - digamma (1 + k) -
    digamma (n + k) with hδ
  set h : ℕ → ℂ := fun k => if k ≤ l then f k * δ k else
    (-1) ^ l * (l.factorial : ℂ) * ((k - l - 1).factorial : ℂ) * pochhammer (-(m : ℂ)) k /
      (pochhammer n k * (k.factorial : ℂ)) with hh
  have hf0 : ∀ k, l < k → f k = 0 := fun k hk => by
    simp only [hf, gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hk, mul_zero, zero_div]
  have hh0 : ∀ k, m < k → h k = 0 := fun k hk => by
    simp only [hh, ite_eq_right_iff.mpr (fun h => absurd h (by omega : ¬ k ≤ l)),
      pochhammer_neg_nat_eq_zero hk, mul_zero, zero_div]
  have hr : 1 ≤ (ofScalars ℂ h).radius :=
    one_le_radius_of_le_gaussHypergeometricCoeff 1 1 1 (C := 0) (m + 1) fun k hk => by
      rw [hh0 k (by omega)]; simp
  have hH := hasFPowerSeriesOnBall_ofScalars_sum hr
  set H := (ofScalars ℂ h).sum with hHdef
  have hrec : ∀ k : ℕ, (k + 1) * (n + k) * h (k + 1) - (k + -(m : ℂ)) * (k + -(l : ℂ)) * h k +
      2 * (k + 1) * f (k + 1) - (2 * k + -(m : ℂ) + -(l : ℂ)) * f k + (n - 1) * f (k + 1) = 0 := by
    intro k
    have hrec0 := gaussHypergeometricCoeff_recurrence (a := -(m : ℂ)) (b := -(l : ℂ)) hnc k
    rw [← hf] at hrec0
    rcases Nat.lt_trichotomy k l with hkl | rfl | hkl
    · have hk1 : k + 1 ≤ l := hkl
      simp only [hh, ite_eq_left_iff.mpr (fun h => absurd hk1 h),
        ite_eq_left_iff.mpr (fun h => absurd hkl.le h), hδ]
      have hshift : ∀ x : ℂ, (∀ j : ℕ, x ≠ -(j : ℂ)) →
          digamma (x + ((k + 1 : ℕ) : ℂ)) = digamma (x + k) + (x + k)⁻¹ := by
        intro x hx
        rw [show x + ((k + 1 : ℕ) : ℂ) = (x + k) + 1 by push_cast; ring]
        exact digamma_apply_add_one _ (not_neg_nat_add_nat hx k)
      have hne : ∀ x : ℂ, (∀ j : ℕ, x ≠ -(j : ℂ)) → (x + k) * (x + k)⁻¹ = 1 := fun x hx =>
        mul_inv_cancel₀ (by simpa using not_neg_nat_add_nat hx k 0)
      obtain ⟨hdm, hxm⟩ := digamma_one_add_sub_succ (show k < m by omega)
      obtain ⟨hdl, hxl⟩ := digamma_one_add_sub_succ hkl
      rw [hshift 1 h1c, hshift n hnc, hdm, hdl]
      linear_combination (digamma (1 + m - k) + digamma (1 + l - k) - digamma (1 + k) -
          digamma (n + k) - ((m : ℂ) - k)⁻¹ - ((l : ℂ) - k)⁻¹) * hrec0 +
        (-(l : ℂ) + k) * f k * hxm + (-(m : ℂ) + k) * f k * hxl -
        (n + k) * f (k + 1) * hne 1 h1c - (k + 1) * f (k + 1) * hne n hnc
    · simp only [hh, ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
        ite_eq_right_iff.mpr (fun h => absurd h (by omega : ¬ k + 1 ≤ k)),
        hf0 (k + 1) (by omega), show k + 1 - k - 1 = 0 by omega, Nat.factorial_zero]
      have hfm : f k = (-1) ^ k * pochhammer (-(m : ℂ)) k / pochhammer (n : ℂ) k := by
        have : f k = gaussHypergeometricCoeff (-(k : ℂ)) (-(m : ℂ)) n k := by
          simp only [hf, gaussHypergeometricCoeff]; ring
        rw [this, gaussHypergeometricCoeff_neg_nat, Nat.choose_self]; simp
      rw [hfm, pochhammer_succ (-(m : ℂ)) k, pochhammer_succ (n : ℂ) k, Nat.factorial_succ]
      have hpn : pochhammer (n : ℂ) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hnc k
      have hnk : (n : ℂ) + k ≠ 0 := by simpa using not_neg_nat_add_nat hnc k 0
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      push_cast
      field_simp
      ring
    · have hk1 : ¬ k + 1 ≤ l := by omega
      have hk : ¬ k ≤ l := by omega
      simp only [hh, ite_eq_right_iff.mpr (fun h => absurd h hk1),
        ite_eq_right_iff.mpr (fun h => absurd h hk), hf0 k hkl, hf0 (k + 1) (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = l + 1 + j := ⟨k - l - 1, by omega⟩
      rw [show l + 1 + j + 1 - l - 1 = j + 1 by omega, show l + 1 + j - l - 1 = j by omega,
        pochhammer_succ (-(m : ℂ)), pochhammer_succ (n : ℂ), Nat.factorial_succ (l + 1 + j),
            Nat.factorial_succ j]
      have hpn : pochhammer (n : ℂ) (l + 1 + j) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hnc _
      have hnk : (n : ℂ) + ((l + 1 + j : ℕ) : ℂ) ≠ 0 := by
        simpa using not_neg_nat_add_nat hnc (l + 1 + j) 0
      have hkf : ((l + 1 + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((l + 1 + j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hnk h2 ⊢
      field_simp
      ring
  have hpos : ∀ p : ℕ, pochhammer (1 - -(p : ℂ)) (n - 1) ≠ 0 := by
    intro p
    refine pochhammer_ne_zero_of_not_neg_nat (fun k hk => ?_) _
    have := congrArg re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hev : logarithmicSecondBothTerminating m l n =ᶠ[𝓝 z]
      fun v => ₂F₁ (-(m : ℂ)) (-(l : ℂ)) (n : ℂ) v * log v - logSing (-(m : ℂ)) (-(l : ℂ)) n v +
        H v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
      with v hv
    have hv' : v ∈ Metric.eball (0 : ℂ) 1 := mem_eball_one_of_norm_lt_one (by simpa using hv)
    have hsum := hH.hasSum_mul_pow hv'
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (l + 1)]
    have hS : logSing (-(m : ℂ)) (-(l : ℂ)) n v = ∑ j ∈ Finset.range (n - 1),
        ((n - 1).factorial : ℂ) * (j.factorial : ℂ) /
          (((n - j - 2).factorial : ℂ) * pochhammer (m + 1) (j + 1) * pochhammer (l + 1) (j + 1)) *
            ((-v)⁻¹) ^ (j + 1) := by
      simp only [logSing, show (1 : ℂ) - -(m : ℂ) = m + 1 by ring,
        show (1 : ℂ) - -(l : ℂ) = l + 1 by ring]
    have hP : ∑ k ∈ Finset.range (l + 1), h k * v ^ k =
        ∑ k ∈ Finset.range (l + 1), gaussHypergeometricCoeff (-m) (-l) n k * v ^ k *
          (digamma (1 + m - k) + digamma (1 + l - k) - digamma (1 + k) - digamma (n + k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp only [hh, ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_iff.mp hk) h), hδ, hf]
      ring
    have hT : ∑' j : ℕ, h (j + (l + 1)) * v ^ (j + (l + 1)) =
        (-1 : ℂ) ^ l * (l.factorial : ℂ) * ∑ j ∈ Finset.range (m - l),
          (j.factorial : ℂ) * pochhammer (-m) (l + 1 + j) /
            (pochhammer n (l + 1 + j) * ((l + 1 + j).factorial : ℂ)) * v ^ (l + 1 + j) := by
      rw [tsum_eq_sum (s := Finset.range (m - l)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show j + (l + 1) = l + 1 + j by omega]
        simp only [hh, ite_eq_right_iff.mpr (fun h => absurd h (by omega : ¬ l + 1 + j ≤ l)),
          show l + 1 + j - l - 1 = j by omega]
        ring
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [hh0 _ (by omega), zero_mul]
    rw [logarithmicSecondBothTerminating, hS, hP, hT]
    ring
  refine ⟨?_, ?_⟩
  · rw [gaussOperator_congr hev]
    exact gaussOperator_logSolution hn (hpos m) (hpos l) hH hrec hz hs
  · rw [solutionWronskian_congr hev]
    exact wronskian_logSolution_ne_zero hn (hpos m) (hpos l) hH hrec hz hs

end LogSolutions

end DLMF.Hypergeometric
end
end
