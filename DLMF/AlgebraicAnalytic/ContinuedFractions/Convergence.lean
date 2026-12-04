/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import DLMF.AlgebraicAnalytic.ContinuedFractions.Convergents
import Mathlib.Algebra.ContinuedFractions.Translations

/-!
# Convergence of continued fractions (DLMF §1.12(v))

The convergence theorems of Pringsheim and Van Vleck.

## Main results

* `pringsheim_norm_convs_lt_one`, `pringsheim`, `continuedFractionConverges_of_pringsheim`:
  Pringsheim's theorem (DLMF 1.12.25): if `b₀ = 0` and `|b_n| ≥ |a_n| + 1` for `n ≥ 1`, then
  `|C_n| < 1` and `C_n → C` with `|C| ≤ 1`.
* `vanVleck_arg_convs`, `vanVleck_even_odd`, `vanVleck_converges_iff`, `vanVleck_arg_limit`:
  Van Vleck's theorem (DLMF 1.12.26–1.12.28) for `1/(b₁ + 1/(b₂ + ⋯))` with all `b_n` in the
  sector `|ph b_n| < π/2 - δ`.

## Implementation notes

The proof of Pringsheim's theorem is the classical one: the canonical denominators satisfy
`|B_n| - |B_{n-1}| ≥ |a₁ ⋯ a_n|`, so the series 1.12.9 of the convergents is dominated by the
telescoping series `∑ (1/|B_{n-1}| - 1/|B_n|) ≤ 1`. The hypothesis `a_n ≠ 0` of DLMF is not
needed (stronger than DLMF). It is proved in any complete normed field.
-/

public noncomputable section

open Filter Finset GenContFract
open scoped Topology

namespace DLMF.AlgebraicAnalytic

section Pringsheim

variable {K : Type*} [NormedField K] {a b : ℕ → K}

/-- Under the Pringsheim condition the canonical denominators satisfy
`|B_{m+1}| - |B_m| ≥ |a₁ ⋯ a_{m+1}|`. -/
private lemma prod_norm_le_norm_dens_succ_sub_of_pringsheim
    (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (m : ℕ) :
    ∏ k ∈ range (m + 1), ‖a (k + 1)‖ ≤
      ‖(contFrac a b).dens (m + 1)‖ - ‖(contFrac a b).dens m‖ := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, prod_singleton, contFrac_dens_one, contFrac_dens_zero,
      norm_one]
    linarith [h 1 le_rfl]
  | succ m ih =>
    rw [prod_range_succ, contFrac_dens_step]
    have h2 := h (m + 2) (by omega)
    have hn1 : ‖b (m + 2) * (contFrac a b).dens (m + 1)‖ -
        ‖a (m + 2) * (contFrac a b).dens m‖ ≤
        ‖b (m + 2) * (contFrac a b).dens (m + 1) + a (m + 2) * (contFrac a b).dens m‖ := by
      have := norm_sub_norm_le (b (m + 2) * (contFrac a b).dens (m + 1))
        (-(a (m + 2) * (contFrac a b).dens m))
      simpa only [norm_neg, sub_neg_eq_add] using this
    rw [norm_mul, norm_mul] at hn1
    have hd : 0 ≤ ‖(contFrac a b).dens (m + 1)‖ := norm_nonneg _
    have ha : 0 ≤ ‖a (m + 2)‖ := norm_nonneg _
    have key : ‖a (m + 2)‖ * (‖(contFrac a b).dens (m + 1)‖ - ‖(contFrac a b).dens m‖) ≤
        ‖b (m + 2)‖ * ‖(contFrac a b).dens (m + 1)‖ - ‖a (m + 2)‖ * ‖(contFrac a b).dens m‖ -
          ‖(contFrac a b).dens (m + 1)‖ := by
      nlinarith
    calc (∏ k ∈ range (m + 1), ‖a (k + 1)‖) * ‖a (m + 1 + 1)‖
        ≤ (‖(contFrac a b).dens (m + 1)‖ - ‖(contFrac a b).dens m‖) * ‖a (m + 2)‖ :=
          mul_le_mul_of_nonneg_right ih ha
      _ ≤ _ := by linarith

/-- Under the Pringsheim condition `|B_n| ≥ 1`. -/
private lemma one_le_norm_dens_of_pringsheim (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    1 ≤ ‖(contFrac a b).dens n‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have := prod_norm_le_norm_dens_succ_sub_of_pringsheim h m
    have : 0 ≤ ∏ k ∈ range (m + 1), ‖a (k + 1)‖ := prod_nonneg fun _ _ => norm_nonneg _
    linarith

/-- The telescoping bound `|C_{m+1} - C_m| ≤ 1/|B_m| - 1/|B_{m+1}|`. -/
private lemma norm_convs_succ_sub_le_of_pringsheim (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (m : ℕ) :
    ‖(contFrac a b).convs (m + 1) - (contFrac a b).convs m‖ ≤
      1 / ‖(contFrac a b).dens m‖ - 1 / ‖(contFrac a b).dens (m + 1)‖ := by
  have h0 := one_le_norm_dens_of_pringsheim h m
  have h1 := one_le_norm_dens_of_pringsheim h (m + 1)
  have hne0 : (contFrac a b).dens m ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne1 : (contFrac a b).dens (m + 1) ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [contFrac_convs_sub a b m hne0 hne1, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_prod, div_sub_div _ _ (by positivity) (by positivity),
    one_mul, mul_one]
  exact div_le_div_of_nonneg_right (prod_norm_le_norm_dens_succ_sub_of_pringsheim h m)
      (by positivity)

/-- The partial sums of the telescoping bound. -/
private lemma sum_inv_norm_dens_sub_eq (n : ℕ) :
    ∑ m ∈ range n, (1 / ‖(contFrac a b).dens m‖ - 1 / ‖(contFrac a b).dens (m + 1)‖) =
      1 - 1 / ‖(contFrac a b).dens n‖ := by
  rw [sum_range_sub' (fun m => 1 / ‖(contFrac a b).dens m‖), contFrac_dens_zero, norm_one,
    div_one]

/-- DLMF 1.12.25 (Pringsheim's theorem), first part: if `b₀ = 0` and `|b_n| ≥ |a_n| + 1` for
`n ≥ 1`, then the convergents satisfy `|C_n| < 1` (for all `n ≥ 0`; `C₀ = 0`). Stronger than
DLMF: `a_n ≠ 0` is not assumed. -/
@[dlmf 1.12.E25]
theorem pringsheim_norm_convs_lt_one (hb0 : b 0 = 0) (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖)
    (n : ℕ) : ‖(contFrac a b).convs n‖ < 1 := by
  have hsum : ‖(contFrac a b).convs n‖ ≤ 1 - 1 / ‖(contFrac a b).dens n‖ := by
    rw [← sum_inv_norm_dens_sub_eq (a := a) (b := b) n]
    have htel : (contFrac a b).convs n =
        ∑ m ∈ range n, ((contFrac a b).convs (m + 1) - (contFrac a b).convs m) := by
      rw [sum_range_sub (fun m => (contFrac a b).convs m), contFrac_convs_zero, hb0, sub_zero]
    rw [htel]
    exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_convs_succ_sub_le_of_pringsheim h m)
  have := one_le_norm_dens_of_pringsheim h n
  have : 0 < 1 / ‖(contFrac a b).dens n‖ := by positivity
  linarith

/-- DLMF 1.12.25 (Pringsheim's theorem): if `b₀ = 0` and `|b_n| ≥ |a_n| + 1` for `n ≥ 1`, the
continued fraction `a₁/(b₁ + a₂/(b₂ + ⋯))` converges, to a limit `C` with `|C| ≤ 1`. Stronger
than DLMF: `a_n ≠ 0` is not assumed; proved in any complete normed field. -/
@[dlmf 1.12.E25]
theorem pringsheim [CompleteSpace K] (hb0 : b 0 = 0) (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) :
    ∃ C, ‖C‖ ≤ 1 ∧ Tendsto (contFrac a b).convs atTop (𝓝 C) := by
  set d : ℕ → ℝ := fun m => 1 / ‖(contFrac a b).dens m‖ - 1 / ‖(contFrac a b).dens (m + 1)‖
  have hd0 : ∀ m, 0 ≤ d m := fun m =>
    (norm_nonneg _).trans (norm_convs_succ_sub_le_of_pringsheim h m)
  have hds : Summable d := by
    refine summable_of_sum_range_le hd0 (c := 1) fun n => ?_
    rw [sum_inv_norm_dens_sub_eq (a := a) (b := b) n]
    have := one_le_norm_dens_of_pringsheim h n
    have : 0 < 1 / ‖(contFrac a b).dens n‖ := by positivity
    linarith
  have hc : CauchySeq (contFrac a b).convs := by
    refine cauchySeq_of_dist_le_of_summable d (fun m => ?_) hds
    rw [dist_comm, dist_eq_norm]
    exact norm_convs_succ_sub_le_of_pringsheim h m
  obtain ⟨C, hC⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨C, le_of_tendsto' hC.norm fun n => (pringsheim_norm_convs_lt_one hb0 h n).le, hC⟩

/-- DLMF §1.12(v): under the Pringsheim condition 1.12.25 the continued fraction converges in
the sense of `ContinuedFractionConverges`. -/
@[dlmf 1.12.E25]
theorem continuedFractionConverges_of_pringsheim [CompleteSpace K] (hb0 : b 0 = 0)
    (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) : ContinuedFractionConverges a b :=
  let ⟨C, _, hC⟩ := pringsheim hb0 h
  ⟨C, hC⟩

end Pringsheim

section VanVleck

/-- DLMF 1.12.26–1.12.27 (Van Vleck's theorem, first part): if `b₀ = 0`, all partial numerators
are `1`, and `-π/2 + δ < ph b_n < π/2 - δ` for `n ≥ 1` (`δ > 0`), then the convergents satisfy
`-π/2 + δ < ph C_n < π/2 - δ` for `n ≥ 1` (in particular `C_n ≠ 0`). -/
@[dlmf 1.12.E26, dlmf 1.12.E27]
theorem vanVleck_arg_convs {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) (n : ℕ) (hn : 1 ≤ n) :
    (contFrac (fun _ => 1) b).convs n ≠ 0 ∧
      |((contFrac (fun _ => 1) b).convs n).arg| < Real.pi / 2 - δ := by
  let α := Real.pi / 2 - δ
  have hα : 0 < α := (abs_nonneg (b 1).arg).trans_lt (hb 1 le_rfl).2
  have hαπ : α < Real.pi / 2 := by dsimp only [α]; linarith
  have hαcc : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα.le, by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαπ⟩
  have hcone (z : ℂ) (hz : z ≠ 0) : |z.arg| < α ↔ ‖z‖ * Real.cos α < z.re := by
    rw [← Complex.norm_mul_cos_arg z, ← Real.cos_abs z.arg,
      mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hz)]
    exact (Real.strictAntiOn_cos.lt_iff_gt hαcc
      ⟨abs_nonneg z.arg, Complex.abs_arg_le_pi z⟩).symm
  have hadd {z w : ℂ} (hz : z ≠ 0 ∧ |z.arg| < α) (hw : w ≠ 0 ∧ |w.arg| < α) :
      z + w ≠ 0 ∧ |(z + w).arg| < α := by
    have hc : ‖z + w‖ * Real.cos α < (z + w).re := by
      calc
        _ ≤ (‖z‖ + ‖w‖) * Real.cos α :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) hcos.le
        _ = ‖z‖ * Real.cos α + ‖w‖ * Real.cos α := add_mul _ _ _
        _ < z.re + w.re := add_lt_add ((hcone z hz.1).mp hz.2) ((hcone w hw.1).mp hw.2)
        _ = _ := rfl
    have hne : z + w ≠ 0 := by
      intro h
      simp only [h, norm_zero, zero_mul, Complex.zero_re] at hc
      exact (lt_irrefl _ hc)
    exact ⟨hne, (hcone _ hne).mpr hc⟩
  have hinv {z : ℂ} (hz : z ≠ 0 ∧ |z.arg| < α) : z⁻¹ ≠ 0 ∧ |z⁻¹.arg| < α :=
    ⟨inv_ne_zero hz.1, by simpa only [Complex.abs_arg_inv] using hz.2⟩
  have htail (m : ℕ) : ∀ c : ℕ → ℂ,
      (∀ k, c k ≠ 0 ∧ |(c k).arg| < α) →
      (contFrac (fun _ => 1) c).convs' m ≠ 0 ∧
        |((contFrac (fun _ => 1) c).convs' m).arg| < α := by
    induction m with
    | zero => intro c hc; simpa only [zeroth_conv'_eq_h, contFrac, ofFun] using hc 0
    | succ m ih =>
      intro c hc
      rw [contFrac_convs'_succ]
      simp only [one_div]
      exact hadd (hc 0) (hinv (ih (fun j => c (j + 1)) fun j => hc _))
  have hden : ∀ k, 1 ≤ k → k ≤ n → contFracTail (fun _ => (1 : ℂ)) b k n ≠ 0 := by
    intro k hk _
    exact (htail (n - k) (fun j => b (j + k)) fun j => hb _ (by omega)).1
  obtain ⟨heq, -⟩ := contFrac_convs'_eq_convs n (fun _ => (1 : ℂ)) b hden
  rw [← heq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [contFrac_convs'_succ, hb0, zero_add]
  simp only [one_div]
  exact hinv (htail m (fun j => b (j + 1)) fun j => hb _ (by omega))

/-- If `ℜ b_n > 0` for `n ≥ 1`, the denominators of `1/(b₁ + 1/(b₂ + ⋯))` do not vanish, and
the ratios `B_{n+1}/B_n` have positive real part. -/
theorem contFrac_dens_ne_zero_of_re_pos {b : ℕ → ℂ} (hb : ∀ n, 1 ≤ n → 0 < (b n).re) (n : ℕ) :
    (contFrac (fun _ => 1) b).dens n ≠ 0 ∧
      0 < ((contFrac (fun _ => 1) b).dens (n + 1) / (contFrac (fun _ => 1) b).dens n).re := by
  have hinv {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h => by simp [h] at hz)
  induction n with
  | zero =>
    rw [contFrac_dens_zero, contFrac_dens_one, div_one]
    exact ⟨one_ne_zero, hb 1 le_rfl⟩
  | succ n ih =>
    obtain ⟨-, hr⟩ := ih
    have h1 : (contFrac (fun _ => 1) b).dens (n + 1) ≠ 0 := by
      intro h; rw [h, zero_div, Complex.zero_re] at hr; exact lt_irrefl _ hr
    refine ⟨h1, ?_⟩
    have heq : (contFrac (fun _ => 1) b).dens (n + 2) / (contFrac (fun _ => 1) b).dens (n + 1) =
        b (n + 2) + ((contFrac (fun _ => 1) b).dens (n + 1) /
          (contFrac (fun _ => 1) b).dens n)⁻¹ := by
      rw [contFrac_dens_step, inv_div]
      field_simp
    rw [heq, Complex.add_re]
    exact add_pos (hb _ (by omega)) (hinv hr)

/-- If `∑ |b_n| < ∞`, the denominators of `1/(b₁ + 1/(b₂ + ⋯))` are bounded by
`∏_{k ≤ n} (1 + |b_k|) ≤ exp (∑ |b_k|)`. -/
theorem norm_contFrac_dens_le_exp {b : ℕ → ℂ} (hs : Summable fun n => ‖b (n + 1)‖) (n : ℕ) :
    ‖(contFrac (fun _ => 1) b).dens n‖ ≤ Real.exp (∑' k, ‖b (k + 1)‖) := by
  let P (n : ℕ) : ℝ := ∏ k ∈ range n, (1 + ‖b (k + 1)‖)
  have hP1 (n : ℕ) : 1 ≤ P n := one_le_prod₀ fun k _ => by linarith [norm_nonneg (b (k + 1))]
  have hPs (n : ℕ) : P (n + 1) = P n * (1 + ‖b (n + 1)‖) := prod_range_succ _ _
  have hmono (n : ℕ) : P n ≤ P (n + 1) := by
    rw [hPs]
    exact le_mul_of_one_le_right (by linarith [hP1 n]) (by linarith [norm_nonneg (b (n + 1))])
  have key (n : ℕ) : ‖(contFrac (fun _ => 1) b).dens n‖ ≤ P n ∧
      ‖(contFrac (fun _ => 1) b).dens (n + 1)‖ ≤ P (n + 1) := by
    induction n with
    | zero =>
      refine ⟨by simp [P], ?_⟩
      rw [contFrac_dens_one]
      show ‖b 1‖ ≤ ∏ k ∈ range 1, (1 + ‖b (k + 1)‖)
      rw [prod_range_one]
      linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [contFrac_dens_step, one_mul, hPs (n + 1)]
      calc _ ≤ ‖b (n + 2)‖ * ‖(contFrac (fun _ => 1) b).dens (n + 1)‖ +
            ‖(contFrac (fun _ => 1) b).dens n‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖b (n + 2)‖ * P (n + 1) + P (n + 1) := by
            gcongr
            · exact ih.2
            · exact ih.1.trans (hmono n)
        _ = _ := by ring
  refine (key n).1.trans ?_
  calc P n ≤ ∏ k ∈ range n, Real.exp ‖b (k + 1)‖ := by
        show ∏ k ∈ range n, (1 + ‖b (k + 1)‖) ≤ _
        gcongr with k
        linarith [Real.add_one_le_exp ‖b (k + 1)‖]
    _ = Real.exp (∑ k ∈ range n, ‖b (k + 1)‖) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun k _ => norm_nonneg _)

/-- DLMF 1.12.28, the easy direction (Stern–Stolz): under 1.12.26, if `1/(b₁ + 1/(b₂ + ⋯))`
converges then `∑_{n ≥ 1} |b_n| = ∞`. -/
theorem vanVleck_not_summable_of_converges {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ)
    (hC : ContinuedFractionConverges (fun _ => 1) b) : ¬ Summable fun n => ‖b (n + 1)‖ := by
  intro hs
  have hre (n : ℕ) (hn : 1 ≤ n) : 0 < (b n).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp ((hb n hn).2.trans (by linarith))).resolve_right
      (hb n hn).1
  set M := Real.exp (∑' k, ‖b (k + 1)‖)
  have hM : 0 < M := Real.exp_pos _
  obtain ⟨C, hC⟩ := hC
  have hdiff : Tendsto (fun m => (contFrac (fun _ => 1) b).convs (m + 1) -
      (contFrac (fun _ => 1) b).convs m) atTop (𝓝 0) := by
    have h := (hC.comp (tendsto_add_atTop_nat 1)).sub hC
    rw [sub_self] at h
    exact h
  obtain ⟨m, hm⟩ :=
    (hdiff.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < 1 / M ^ 2))).exists
  replace hm : ‖(contFrac (fun _ => 1) b).convs (m + 1) - (contFrac (fun _ => 1) b).convs m‖ <
      1 / M ^ 2 := by simpa using hm
  rw [contFrac_convs_sub _ _ m
    (contFrac_dens_ne_zero_of_re_pos hre m).1 (contFrac_dens_ne_zero_of_re_pos hre (m + 1)).1]
    at hm
  simp only [prod_const_one, mul_one, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul] at hm
  have h0 := norm_pos_iff.mpr (contFrac_dens_ne_zero_of_re_pos hre m).1
  have h1 := norm_pos_iff.mpr (contFrac_dens_ne_zero_of_re_pos hre (m + 1)).1
  rw [one_div_lt_one_div (by positivity) (by positivity)] at hm
  have := mul_le_mul (norm_contFrac_dens_le_exp hs m) (norm_contFrac_dens_le_exp hs (m + 1))
    h1.le hM.le
  nlinarith

/-- DLMF §1.12(v) (Van Vleck's theorem, second part): under 1.12.26 the even and odd parts of
`1/(b₁ + 1/(b₂ + ⋯))` converge to finite values, i.e. `C_{2n}` and `C_{2n+1}` converge. -/
@[dlmf 1.12.v]
theorem vanVleck_even_odd {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    (∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n)) atTop (𝓝 C)) ∧
      ∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n + 1)) atTop (𝓝 C) := by
  sorry

/-- DLMF 1.12.28 (Van Vleck's theorem, third part): under 1.12.26 the continued fraction
`1/(b₁ + 1/(b₂ + ⋯))` converges iff `∑_{n ≥ 1} |b_n| = ∞`. -/
@[dlmf 1.12.E28]
theorem vanVleck_converges_iff {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    ContinuedFractionConverges (fun _ => 1) b ↔ ¬ Summable fun n => ‖b (n + 1)‖ := by
  sorry

/-- DLMF §1.12(v) (Van Vleck's theorem, last part): under 1.12.26, if the continued fraction
converges to `C`, then `|ph C| ≤ π/2`. -/
@[dlmf 1.12.v]
theorem vanVleck_arg_limit {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) {C : ℂ}
    (hC : Tendsto (contFrac (fun _ => 1) b).convs atTop (𝓝 C)) : |C.arg| ≤ Real.pi / 2 := by
  rw [Complex.abs_arg_le_pi_div_two_iff]
  have hre : Tendsto (fun n => ((contFrac (fun _ => 1) b).convs n).re) atTop (𝓝 C.re) :=
    (Complex.continuous_re.tendsto C).comp hC
  refine ge_of_tendsto hre (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  obtain ⟨-, hn'⟩ := vanVleck_arg_convs hδ hb0 hb n hn
  have : |((contFrac (fun _ => 1) b).convs n).arg| ≤ Real.pi / 2 := by linarith
  exact Complex.abs_arg_le_pi_div_two_iff.mp this

end VanVleck

end DLMF.AlgebraicAnalytic
