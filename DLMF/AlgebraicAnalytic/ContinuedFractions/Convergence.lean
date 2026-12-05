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

Van Vleck's convergence criterion 1.12.28 is proved by an elementary argument. The quantity
`P_n = ℜ(B_{n+1} \overline{B_n})` increases, `P_{n+1} = P_n + ℜ b_{n+2} |B_{n+1}|²`, and all
convergents after `C_{n+1}` lie within `1/P_n` of it (`norm_contFrac_convs_sub_le`). If `P_n`
stays bounded, the recurrence bounds `|B_n|` above, the inequality `|B_{n+1}| |B_n| ≥ ℜ b₁`
bounds it below, and then `∑ |b_n| < ∞`. The hypothesis `b₀ = 0` is not needed for the
convergence statements.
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

/-- The quantity `P_n = ℜ(B_{n+1} \overline{B_n})` of `1/(b₁ + 1/(b₂ + ⋯))` satisfies
`P_{n+1} = P_n + ℜ b_{n+2} |B_{n+1}|²`. -/
theorem re_contFrac_dens_mul_conj_step (b : ℕ → ℂ) (n : ℕ) :
    ((contFrac (fun _ => 1) b).dens (n + 2) *
        starRingEnd ℂ ((contFrac (fun _ => 1) b).dens (n + 1))).re =
      ((contFrac (fun _ => 1) b).dens (n + 1) *
          starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re +
        (b (n + 2)).re * ‖(contFrac (fun _ => 1) b).dens (n + 1)‖ ^ 2 := by
  rw [contFrac_dens_step, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_im,
    Complex.mul_im]
  ring

/-- If `ℜ b_n > 0` for `n ≥ 1`, then `P_n = ℜ(B_{n+1} \overline{B_n})` is increasing and
`ℜ b₁ ≤ P_n ≤ |B_{n+1}| |B_n|`. -/
theorem re_contFrac_dens_mul_conj_bounds {b : ℕ → ℂ} (hb : ∀ n, 1 ≤ n → 0 < (b n).re) :
    Monotone (fun n => ((contFrac (fun _ => 1) b).dens (n + 1) *
        starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re) ∧
      ∀ n, (b 1).re ≤ ((contFrac (fun _ => 1) b).dens (n + 1) *
          starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re ∧
        ((contFrac (fun _ => 1) b).dens (n + 1) *
          starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re ≤
          ‖(contFrac (fun _ => 1) b).dens (n + 1)‖ * ‖(contFrac (fun _ => 1) b).dens n‖ := by
  have hmono : Monotone (fun n => ((contFrac (fun _ => 1) b).dens (n + 1) *
      starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [re_contFrac_dens_mul_conj_step]
    have := (hb (n + 2) (by omega)).le
    simp only [le_add_iff_nonneg_right]
    positivity
  refine ⟨hmono, fun n => ⟨?_, ?_⟩⟩
  · refine le_of_eq_of_le ?_ (hmono (Nat.zero_le n))
    simp [contFrac_dens_one]
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]

/-- If `ℜ t ≥ 0`, then `|t| ℜ(x \overline{y}) ≤ |x| |x + y t|`. -/
theorem norm_mul_re_mul_conj_le (x y t : ℂ) (ht : 0 ≤ t.re) :
    ‖t‖ * (x * starRingEnd ℂ y).re ≤ ‖x‖ * ‖x + y * t‖ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [norm_zero, zero_mul, mul_zero, add_zero]
    positivity
  have h1 : ‖x‖ * ‖x + y * t‖ =
      ‖t‖ * ‖(‖x‖ ^ 2 : ℂ) * t⁻¹ + starRingEnd ℂ x * y‖ := by
    rw [← Complex.norm_conj x, ← norm_mul, ← norm_mul, ← Complex.conj_mul']
    congr 1
    field_simp
    rw [Complex.conj_conj]
  rw [h1]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Complex.re_le_norm _)) (norm_nonneg _)
  have h2 : 0 ≤ ((‖x‖ ^ 2 : ℂ) * t⁻¹).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg (by positivity) (div_nonneg ht (Complex.normSq_nonneg _))
  have h3 : (starRingEnd ℂ x * y).re = (x * starRingEnd ℂ y).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.add_re, h3]
  linarith

/-- Splitting of the continuants of `1/(b₁ + 1/(b₂ + ⋯))` at index `n + 1`:
`A_{n+1+j} = A_{n+1} B'_j + A_n A'_j` and `B_{n+1+j} = B_{n+1} B'_j + B_n A'_j`, where `A'_j`,
`B'_j` are the continuants of the tail `1/(b_{n+2} + 1/(b_{n+3} + ⋯))` (with `b'₀ = 0`). -/
theorem contFrac_conts_split {K : Type*} [Field K] (b b' : ℕ → K) (n : ℕ)
    (hb'0 : b' 0 = 0) (hb' : ∀ i, 1 ≤ i → b' i = b (i + (n + 1))) (j : ℕ) :
    (contFrac (fun _ => 1) b).nums (n + 1 + j) =
        (contFrac (fun _ => 1) b).nums (n + 1) * (contFrac (fun _ => 1) b').dens j +
          (contFrac (fun _ => 1) b).nums n * (contFrac (fun _ => 1) b').nums j ∧
      (contFrac (fun _ => 1) b).dens (n + 1 + j) =
        (contFrac (fun _ => 1) b).dens (n + 1) * (contFrac (fun _ => 1) b').dens j +
          (contFrac (fun _ => 1) b).dens n * (contFrac (fun _ => 1) b').nums j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · simp [hb'0]
    · have h1 : b' 1 = b (n + 2) := by rw [hb' 1 le_rfl]; ring_nf
      simp only [contFrac_nums_one, contFrac_dens_one, h1, hb'0, mul_zero, zero_add, mul_one]
      exact ⟨by rw [contFrac_nums_step]; ring, by rw [contFrac_dens_step]; ring⟩
    · obtain ⟨n1, d1⟩ := ih (j + 1) (by omega)
      obtain ⟨n0, d0⟩ := ih j (by omega)
      have h2 : b' (j + 2) = b (n + 1 + j + 2) := by rw [hb' (j + 2) (by omega)]; ring_nf
      rw [show n + 1 + (j + 1 + 1) = n + 1 + j + 2 by ring,
        contFrac_nums_step _ b (n + 1 + j), contFrac_dens_step _ b (n + 1 + j),
        contFrac_nums_step _ b' j, contFrac_dens_step _ b' j, h2]
      rw [show n + 1 + j + 1 = n + 1 + (j + 1) by ring, n1, d1, n0, d0]
      constructor <;> ring

/-- Under 1.12.26, `ℜ b_n > 0` for `n ≥ 1`. -/
theorem re_pos_of_abs_arg_lt {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) (n : ℕ) (hn : 1 ≤ n) :
    0 < (b n).re :=
  (Complex.abs_arg_lt_pi_div_two_iff.mp ((hb n hn).2.trans (by linarith))).resolve_right
    (hb n hn).1

/-- Under 1.12.26 the convergents of `1/(b₁ + 1/(b₂ + ⋯))` satisfy
`|C_{n+1+j} - C_{n+1}| ≤ 1/P_n`, where `P_n = ℜ(B_{n+1} \overline{B_n})`: all later convergents
lie in the disc that is the image of the right half-plane under the `(n+1)`-st approximant. -/
theorem norm_contFrac_convs_sub_le {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) (n j : ℕ) :
    ‖(contFrac (fun _ => 1) b).convs (n + 1 + j) - (contFrac (fun _ => 1) b).convs (n + 1)‖ ≤
      1 / ((contFrac (fun _ => 1) b).dens (n + 1) *
        starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re := by
  set b' : ℕ → ℂ := fun i => if i = 0 then 0 else b (i + (n + 1))
  have hb'0 : b' 0 = 0 := by simp [b']
  have hb'e : ∀ i, 1 ≤ i → b' i = b (i + (n + 1)) := fun i hi => by
    simp [b', show i ≠ 0 by omega]
  have hb' : ∀ i, 1 ≤ i → b' i ≠ 0 ∧ |(b' i).arg| < Real.pi / 2 - δ := fun i hi => by
    rw [hb'e i hi]; exact hb _ (by omega)
  obtain ⟨hA, hB⟩ := contFrac_conts_split b b' n hb'0 hb'e j
  have hB' := (contFrac_dens_ne_zero_of_re_pos (re_pos_of_abs_arg_lt hδ hb') j).1
  have hB1 := (contFrac_dens_ne_zero_of_re_pos (re_pos_of_abs_arg_lt hδ hb) (n + 1)).1
  have hBj := (contFrac_dens_ne_zero_of_re_pos (re_pos_of_abs_arg_lt hδ hb) (n + 1 + j)).1
  set t := (contFrac (fun _ => (1 : ℂ)) b').convs j with ht_def
  have ht : 0 ≤ t.re := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [t, hb'0]
    · obtain ⟨hne, harg⟩ := vanVleck_arg_convs hδ hb'0 hb' j hj
      exact ((Complex.abs_arg_lt_pi_div_two_iff.mp (harg.trans (by linarith))).resolve_right
        hne).le
  have hA' : (contFrac (fun _ => (1 : ℂ)) b').nums j = t * (contFrac (fun _ => 1) b').dens j := by
    rw [ht_def, convs, div_mul_cancel₀ _ hB']
  rw [hA'] at hA hB
  have hden :
      (contFrac (fun _ => 1) b).dens (n + 1) + (contFrac (fun _ => 1) b).dens n * t ≠ 0 := by
    intro h0
    apply hBj
    rw [hB]
    linear_combination (contFrac (fun _ => 1) b').dens j * h0
  have hdet := contFrac_det' (fun _ => (1 : ℂ)) b n
  simp only [prod_const_one, mul_one] at hdet
  have key : (contFrac (fun _ => 1) b).convs (n + 1 + j) - (contFrac (fun _ => 1) b).convs (n + 1) =
      -((-1) ^ n * t) / ((contFrac (fun _ => 1) b).dens (n + 1) *
        ((contFrac (fun _ => 1) b).dens (n + 1) + (contFrac (fun _ => 1) b).dens n * t)) := by
    have e1 : (contFrac (fun _ => 1) b).nums (n + 1 + j) = ((contFrac (fun _ => 1) b).nums (n + 1)
        + (contFrac (fun _ => 1) b).nums n * t) * (contFrac (fun _ => 1) b').dens j := by
      rw [hA]; ring
    have e2 : (contFrac (fun _ => 1) b).dens (n + 1 + j) = ((contFrac (fun _ => 1) b).dens (n + 1)
        + (contFrac (fun _ => 1) b).dens n * t) * (contFrac (fun _ => 1) b').dens j := by
      rw [hB]; ring
    rw [convs, convs, e1, e2, mul_div_mul_right _ _ hB', div_sub_div _ _ hden hB1,
      div_eq_div_iff (mul_ne_zero hden hB1) (mul_ne_zero hB1 hden)]
    linear_combination (-t * (contFrac (fun _ => 1) b).dens (n + 1) *
      ((contFrac (fun _ => 1) b).dens (n + 1) + (contFrac (fun _ => 1) b).dens n * t)) * hdet
  have hP := ((re_contFrac_dens_mul_conj_bounds (re_pos_of_abs_arg_lt hδ hb)).2 n).1
  have hP0 := re_pos_of_abs_arg_lt hδ hb 1 le_rfl
  rw [key, norm_div, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_mul, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  exact norm_mul_re_mul_conj_le _ _ t ht

/-- Under 1.12.26, `sin δ |b_n| ≤ ℜ b_n` for `n ≥ 1`. -/
theorem sin_mul_norm_le_re_of_abs_arg_lt {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) (n : ℕ) (hn : 1 ≤ n) :
    Real.sin δ * ‖b n‖ ≤ (b n).re := by
  rw [← Complex.norm_mul_cos_arg, mul_comm, ← Real.cos_abs (b n).arg, ← Real.cos_pi_div_two_sub]
  refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_
    (hb n hn).2.le) (norm_nonneg _)
  linarith [Real.pi_pos]

/-- Under 1.12.26, if `P_n = ℜ(B_{n+1} \overline{B_n})` is bounded above, then
`∑_{n ≥ 1} |b_n| < ∞`. The denominators are then bounded, by
`|B_{n+2}| ≤ |B_n| (1 + |b_{n+2}| |B_{n+1}|² / ℜ b₁)`, and hence bounded away from zero, since
`|B_{n+1}| |B_n| ≥ P_n ≥ ℜ b₁`. -/
theorem summable_of_re_contFrac_dens_mul_conj_le {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) {T : ℝ}
    (hT : ∀ n, ((contFrac (fun _ => 1) b).dens (n + 1) *
        starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re ≤ T) :
    Summable fun n => ‖b (n + 1)‖ := by
  set B := (contFrac (fun _ => (1 : ℂ)) b).dens with hBdef
  set p := (b 1).re
  have hre := re_pos_of_abs_arg_lt hδ hb
  have hp : 0 < p := hre 1 le_rfl
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ
    (by linarith [abs_nonneg (b 1).arg, (hb 1 le_rfl).2, Real.pi_pos])
  have hprod (n : ℕ) : p ≤ ‖B (n + 1)‖ * ‖B n‖ :=
    ((re_contFrac_dens_mul_conj_bounds hre).2 n).1.trans
      ((re_contFrac_dens_mul_conj_bounds hre).2 n).2
  -- the weighted sums `∑ |b_{k+2}| |B_{k+1}|²` are bounded
  have hsum (m : ℕ) : ∑ k ∈ range m, ‖b (k + 2)‖ * ‖B (k + 1)‖ ^ 2 ≤ T / Real.sin δ := by
    have key : Real.sin δ * ∑ k ∈ range m, ‖b (k + 2)‖ * ‖B (k + 1)‖ ^ 2 ≤
        (B (m + 1) * starRingEnd ℂ (B m)).re - p := by
      induction m with
      | zero => simp [B, p, contFrac_dens_one]
      | succ m ih =>
        rw [re_contFrac_dens_mul_conj_step, sum_range_succ, mul_add]
        have := sin_mul_norm_le_re_of_abs_arg_lt hδ hb (m + 2) (by omega)
        nlinarith [sq_nonneg ‖B (m + 1)‖]
    rw [le_div_iff₀ hsin, mul_comm]
    linarith [hT m]
  set u : ℕ → ℝ := fun k => ‖b (k + 2)‖ * ‖B (k + 1)‖ ^ 2 / p
  have hu0 (k : ℕ) : 0 ≤ u k := by positivity
  have hstep (k : ℕ) : ‖B (k + 2)‖ ≤ ‖B k‖ * (1 + u k) := by
    have h1 : ‖b (k + 2)‖ * ‖B (k + 1)‖ ≤ ‖B k‖ * u k := by
      simp only [u]
      rw [mul_div_assoc', le_div_iff₀ hp]
      have := mul_le_mul_of_nonneg_left (hprod k)
        (mul_nonneg (norm_nonneg (b (k + 2))) (norm_nonneg (B (k + 1))))
      nlinarith
    calc ‖B (k + 2)‖ ≤ ‖b (k + 2)‖ * ‖B (k + 1)‖ + ‖B k‖ := by
          rw [hBdef, contFrac_dens_step, one_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ _ := by linarith
  set K0 := max 1 ‖b 1‖
  have hbound (n : ℕ) : ‖B n‖ ≤ K0 * Real.exp (∑ k ∈ range n, u k) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | k
      · simp [B, K0]
      · have h1 : B 1 = b 1 := contFrac_dens_one _ _
        simp only [zero_add, h1, range_one, sum_singleton]
        exact (le_max_right 1 ‖b 1‖).trans (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ K0)
          (Real.one_le_exp (hu0 0)))
      · refine (hstep k).trans ?_
        have hk := ih k (by omega)
        have hs : ∑ i ∈ range k, u i + u k ≤ ∑ i ∈ range (k + 2), u i := by
          rw [sum_range_succ, sum_range_succ]; linarith [hu0 (k + 1)]
        calc ‖B k‖ * (1 + u k) ≤ K0 * Real.exp (∑ i ∈ range k, u i) * Real.exp (u k) := by
              gcongr
              linarith [Real.add_one_le_exp (u k)]
          _ ≤ _ := by
              rw [mul_assoc, ← Real.exp_add]
              gcongr
  have hdiv (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) : ∑ i ∈ s, f i / c = (∑ i ∈ s, f i) / c := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  set K := K0 * Real.exp (T / Real.sin δ / p)
  have hK (n : ℕ) : ‖B n‖ ≤ K := by
    refine (hbound n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    simp only [u, hdiv]
    exact div_le_div_of_nonneg_right (hsum n) hp.le
  have hKpos : 0 < K := by positivity
  have hlow (k : ℕ) : p / K ≤ ‖B (k + 1)‖ := by
    rw [div_le_iff₀ hKpos]
    exact (hprod (k + 1)).trans (by rw [mul_comm]; gcongr; exact hK _)
  have hb2 (k : ℕ) : ‖b (k + 2)‖ ≤ ‖b (k + 2)‖ * ‖B (k + 1)‖ ^ 2 / (p / K) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    gcongr
    exact hlow k
  refine (summable_nat_add_iff 1).mp (summable_of_sum_range_le (c := T / Real.sin δ / (p / K) ^ 2)
    (fun _ => norm_nonneg _) fun m => ?_)
  refine (sum_le_sum fun k _ => hb2 k).trans ?_
  rw [hdiv]
  exact div_le_div_of_nonneg_right (hsum m) (by positivity)

/-- DLMF 1.12.28, the direction `←`: under 1.12.26, if `∑_{n ≥ 1} |b_n| = ∞` then
`1/(b₁ + 1/(b₂ + ⋯))` converges. Then `P_n = ℜ(B_{n+1} \overline{B_n}) → ∞`, and
`|C_{n+1+j} - C_{n+1}| ≤ 1/P_n`. -/
theorem continuedFractionConverges_of_not_summable {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ)
    (hns : ¬ Summable fun n => ‖b (n + 1)‖) : ContinuedFractionConverges (fun _ => 1) b := by
  obtain ⟨hmono, hbd⟩ := re_contFrac_dens_mul_conj_bounds (re_pos_of_abs_arg_lt hδ hb)
  have hP0 := re_pos_of_abs_arg_lt hδ hb 1 le_rfl
  have htend : Tendsto (fun n => ((contFrac (fun _ => 1) b).dens (n + 1) *
      starRingEnd ℂ ((contFrac (fun _ => 1) b).dens n)).re) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun T => ?_
    by_contra h
    simp only [not_exists, not_le] at h
    exact hns (summable_of_re_contFrac_dens_mul_conj_le hδ hb (T := T) fun n => (h n).le)
  have hc : CauchySeq (contFrac (fun _ => 1) b).convs := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (1 / ε)).exists
    refine ⟨N + 1, fun m hm => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_eq_norm]
    refine (norm_contFrac_convs_sub_le hδ hb N j).trans_lt ?_
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ (by linarith [(hbd N).1])]
    linarith
  exact cauchySeq_tendsto_of_complete hc

/-- Under 1.12.26 with `∑_{n ≥ 1} |b_n| < ∞`, the steps of the even and odd parts satisfy
`|C_{n+2} - C_n| ≤ |b_{n+2}| (E/ℜ b₁)²`, where `E = exp (∑ |b_k|)` bounds `|B_n|`. -/
theorem norm_contFrac_convs_add_two_sub_le {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ)
    (hs : Summable fun n => ‖b (n + 1)‖) (n : ℕ) :
    ‖(contFrac (fun _ => 1) b).convs (n + 2) - (contFrac (fun _ => 1) b).convs n‖ ≤
      ‖b (n + 2)‖ * (Real.exp (∑' k, ‖b (k + 1)‖) / (b 1).re) ^ 2 := by
  have hre := re_pos_of_abs_arg_lt hδ hb
  set B := (contFrac (fun _ => (1 : ℂ)) b).dens with hBdef
  set E := Real.exp (∑' k, ‖b (k + 1)‖)
  set p := (b 1).re
  have hp : 0 < p := hre 1 le_rfl
  have hlow (m : ℕ) : 1 ≤ E / p * ‖B m‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, one_mul]
    have h := ((re_contFrac_dens_mul_conj_bounds hre).2 m).1.trans
      ((re_contFrac_dens_mul_conj_bounds hre).2 m).2
    have hE := norm_contFrac_dens_le_exp hs (m + 1)
    nlinarith [norm_nonneg (B m)]
  have hne (m : ℕ) : B m ≠ 0 := (contFrac_dens_ne_zero_of_re_pos hre m).1
  have e : (contFrac (fun _ => 1) b).convs (n + 2) - (contFrac (fun _ => 1) b).convs n =
      (-1) ^ n * b (n + 2) / (B n * B (n + 2)) := by
    have s1 := contFrac_convs_sub (fun _ => (1 : ℂ)) b (n + 1) (hne (n + 1)) (hne (n + 2))
    have s0 := contFrac_convs_sub (fun _ => (1 : ℂ)) b n (hne n) (hne (n + 1))
    simp only [prod_const_one, mul_one] at s0 s1
    rw [show (contFrac (fun _ => 1) b).convs (n + 2) - (contFrac (fun _ => 1) b).convs n =
      ((contFrac (fun _ => 1) b).convs (n + 1 + 1) - (contFrac (fun _ => 1) b).convs (n + 1)) +
        ((contFrac (fun _ => 1) b).convs (n + 1) - (contFrac (fun _ => 1) b).convs n) by ring,
      s1, s0, div_add_div _ _ (mul_ne_zero (hne _) (hne _)) (mul_ne_zero (hne _) (hne _)),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (mul_ne_zero (hne _) (hne _)))
        (mul_ne_zero (hne _) (hne _)), hBdef, contFrac_dens_step]
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr (hne n)) (norm_pos_iff.mpr (hne (n + 2))))]
  have h0 := hlow n
  have h2 := hlow (n + 2)
  have hb2 := norm_nonneg (b (n + 2))
  calc ‖b (n + 2)‖ ≤ ‖b (n + 2)‖ * ((E / p * ‖B n‖) * (E / p * ‖B (n + 2)‖)) :=
        le_mul_of_one_le_right hb2 (one_le_mul_of_one_le_of_one_le h0 h2)
    _ = _ := by ring

-- stronger than DLMF: `b₀ = 0` is not assumed.
/-- DLMF §1.12(v) (Van Vleck's theorem, second part): under 1.12.26 the even and odd parts of
`b₀ + 1/(b₁ + 1/(b₂ + ⋯))` converge to finite values, i.e. `C_{2n}` and `C_{2n+1}` converge.
Stronger than DLMF, which assumes `b₀ = 0`. -/
@[dlmf 1.12.v]
theorem vanVleck_even_odd' {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    (∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n)) atTop (𝓝 C)) ∧
      ∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n + 1)) atTop (𝓝 C) := by
  by_cases hs : Summable fun n => ‖b (n + 1)‖
  · set c := (Real.exp (∑' k, ‖b (k + 1)‖) / (b 1).re) ^ 2
    have hstep := norm_contFrac_convs_add_two_sub_le hδ hb hs
    have hsub (f : ℕ → ℕ) (hf : Function.Injective f) :
        Summable fun k => ‖b (f k + 1)‖ * c := (hs.comp_injective hf).mul_right c
    constructor
    · refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (fun k => ?_)
        (hsub (fun k => 2 * k + 1) fun i j h => by simp only at h; omega))
      rw [dist_comm, dist_eq_norm, show 2 * (k + 1) = 2 * k + 2 by ring]
      exact hstep (2 * k)
    · refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (fun k => ?_)
        (hsub (fun k => 2 * k + 2) fun i j h => by simp only at h; omega))
      rw [dist_comm, dist_eq_norm, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
      exact hstep (2 * k + 1)
  · obtain ⟨C, hC⟩ := continuedFractionConverges_of_not_summable hδ hb hs
    exact ⟨⟨C, hC.comp (strictMono_mul_left_of_pos two_pos).tendsto_atTop⟩,
      ⟨C, hC.comp (strictMono_mul_left_of_pos two_pos |>.add_const 1 |>.tendsto_atTop)⟩⟩

/-- DLMF §1.12(v) (Van Vleck's theorem, second part): under 1.12.26 the even and odd parts of
`1/(b₁ + 1/(b₂ + ⋯))` converge to finite values, i.e. `C_{2n}` and `C_{2n+1}` converge. -/
@[dlmf 1.12.v]
theorem vanVleck_even_odd {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (_hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    (∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n)) atTop (𝓝 C)) ∧
      ∃ C, Tendsto (fun n => (contFrac (fun _ => 1) b).convs (2 * n + 1)) atTop (𝓝 C) :=
  vanVleck_even_odd' hδ hb

-- stronger than DLMF: `b₀ = 0` is not assumed.
/-- DLMF 1.12.28 (Van Vleck's theorem, third part): under 1.12.26 the continued fraction
`b₀ + 1/(b₁ + 1/(b₂ + ⋯))` converges iff `∑_{n ≥ 1} |b_n| = ∞`. Stronger than DLMF, which
assumes `b₀ = 0`. -/
@[dlmf 1.12.E28]
theorem vanVleck_converges_iff' {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    ContinuedFractionConverges (fun _ => 1) b ↔ ¬ Summable fun n => ‖b (n + 1)‖ :=
  ⟨vanVleck_not_summable_of_converges hδ hb, continuedFractionConverges_of_not_summable hδ hb⟩

/-- DLMF 1.12.28 (Van Vleck's theorem, third part): under 1.12.26 the continued fraction
`1/(b₁ + 1/(b₂ + ⋯))` converges iff `∑_{n ≥ 1} |b_n| = ∞`. -/
@[dlmf 1.12.E28]
theorem vanVleck_converges_iff {b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (_hb0 : b 0 = 0)
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 ∧ |(b n).arg| < Real.pi / 2 - δ) :
    ContinuedFractionConverges (fun _ => 1) b ↔ ¬ Summable fun n => ‖b (n + 1)‖ :=
  vanVleck_converges_iff' hδ hb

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
