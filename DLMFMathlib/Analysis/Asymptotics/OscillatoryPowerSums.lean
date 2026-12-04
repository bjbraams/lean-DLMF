/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complete asymptotic expansions of oscillatory power sums

Olver, *Asymptotics and Special Functions*, Chapter 8, §5,
pp. 295–299. The constant is a limit of explicitly
renormalized partial sums, including when the original series diverges.
-/

public noncomputable section
open Filter Asymptotics Finset
open scoped Topology
namespace Complex.OscillatoryPowerSum

/-- The triangular coefficient algorithm of Olver, Chapter 8, §5, pp. 295–299.
Its formal identity is `q(1+h)^alpha C(h/(1+h))-C(h)=1`. -/
@[expose] def coefficient (α : ℝ) (q : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then (q - 1)⁻¹ else
    -q / (q - 1) * ∑ j : Fin n,
      coefficient α q j * (Ring.choose (α - j) (n - j) : ℝ)
termination_by n

/-- The zeroth coefficient is the reciprocal geometric-series increment. -/
theorem coefficient_zero (α : ℝ) (q : ℂ) : coefficient α q 0 = (q - 1)⁻¹ := by
  rw [coefficient, ite_eq_left rfl]

/-- The effective finite triangular recurrence for every later coefficient. -/
theorem coefficient_succ (α : ℝ) (q : ℂ) (n : ℕ) :
    coefficient α q (n + 1) = -q / (q - 1) * ∑ j : Fin (n + 1),
      coefficient α q j * (Ring.choose (α - j) (n + 1 - j) : ℝ) := by
  rw [coefficient, ite_eq_right (Nat.succ_ne_zero n)]

/-- The coefficient-by-coefficient formal functional equation. Olver §5. -/
theorem coefficient_functional_equation (α : ℝ) {q : ℂ} (hq : q ≠ 1) (n : ℕ) :
    q * (∑ j ∈ Finset.range (n + 1),
      coefficient α q j * (Ring.choose (α - j) (n - j) : ℝ)) - coefficient α q n =
        if n = 0 then 1 else 0 := by
  have hd : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rcases n with _ | n
  · norm_num [coefficient_zero, Ring.choose_zero_right]
    field_simp
  · rw [Finset.sum_range_succ]
    norm_num only [Nat.sub_self, Ring.choose_zero_right, ofReal_one, mul_one,
      Nat.succ_ne_zero]
    rw [coefficient_succ]
    have hs := Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      coefficient α q j * (Ring.choose (α - j) (n + 1 - j) : ℝ)) (n + 1)
    rw [hs]
    field_simp
    norm_num; ring_nf; simp

/-- The finite oscillatory sum, ending before `n`, used by Olver §5. -/
@[expose] def partialSum (α : ℝ) (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 n, q ^ j * (j : ℂ) ^ (α : ℂ)

/-- The defining ordinary partial sum. -/
theorem partialSum_def (α : ℝ) (q : ℂ) (n : ℕ) :
    partialSum α q n = ∑ j ∈ Finset.Ico 1 n, q ^ j * (j : ℂ) ^ (α : ℂ) := rfl

/-- The oscillatory tail polynomial of length `N`. Olver, Chapter 8, §5. -/
@[expose] def tail (α : ℝ) (q : ℂ) (N n : ℕ) : ℂ :=
  q ^ n * (n : ℂ) ^ (α : ℂ) *
    ∑ s ∈ Finset.range N, coefficient α q s / (n : ℂ) ^ s

/-- The defining finite tail approximation. -/
theorem tail_def (α : ℝ) (q : ℂ) (N n : ℕ) :
    tail α q N n = q ^ n * (n : ℂ) ^ (α : ℂ) *
      ∑ s ∈ Finset.range N, coefficient α q s / (n : ℂ) ^ s := rfl

/-- The constant is the limit after subtracting enough oscillatory terms.
Olver, Chapter 8, §5. It is not a totalized sum of a divergent series. -/
@[expose] def constant (α : ℝ) (q : ℂ) : ℂ :=
  limUnder atTop (fun n : ℕ => partialSum α q n - tail α q (⌈max α 0⌉₊ + 2) n)

/-- The defining regularization limit for the oscillatory constant. -/
theorem constant_def (α : ℝ) (q : ℂ) : constant α q =
    limUnder atTop (fun n : ℕ => partialSum α q n - tail α q (⌈max α 0⌉₊ + 2) n) := rfl

/-- The binomial series remainder of order `M` at `h = 1 / n` is `O(h ^ M)`. -/
theorem isBigO_one_add_inv_rpow_sub_sum (b : ℝ) (M : ℕ) :
    (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ b - ∑ j ∈ range M, Ring.choose b j * (1 / (n : ℝ)) ^ j)
      =O[atTop] fun n : ℕ => (1 / (n : ℝ)) ^ M := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := b)).isBigO_sub_partialSum_pow M
  have h2 := h.comp_tendsto (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine (h2.congr_left fun n => ?_).trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_))
  · simp [FormalMultilinearSeries.partialSum, binomialSeries,
      FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  · simp

/-- The coefficient recursion in polynomial form: multiplying the truncated coefficient
polynomial by the truncated binomial series and by `q` reproduces it, plus one. -/
theorem sum_mul_sum_choose (α : ℝ) {q : ℂ} (hq : q ≠ 1) {N : ℕ} (hN : 0 < N) (h : ℂ) :
    ∑ s ∈ range N, q * coefficient α q s * h ^ s *
        ∑ j ∈ range (N - s), (Ring.choose (α - s) j : ℝ) * h ^ j =
      ∑ s ∈ range N, coefficient α q s * h ^ s + 1 := by
  have hflip := sum_range_diag_flip N fun s j =>
    q * coefficient α q s * (Ring.choose (α - s) j : ℝ) * h ^ (s + j)
  simp_rw [mul_sum]
  have hl : ∀ s ∈ range N, ∑ j ∈ range (N - s), q * coefficient α q s * h ^ s *
      ((Ring.choose (α - s) j : ℝ) * h ^ j) =
      ∑ j ∈ range (N - s), q * coefficient α q s * (Ring.choose (α - s) j : ℝ) * h ^ (s + j) :=
    fun s _ => sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl hl, ← hflip]
  have hm : ∀ m ∈ range N, ∑ k ∈ range (m + 1),
      q * coefficient α q k * (Ring.choose (α - k) (m - k) : ℝ) * h ^ (k + (m - k)) =
      (coefficient α q m + if m = 0 then 1 else 0) * h ^ m := by
    intro m _
    have hfe := sub_eq_iff_eq_add'.mp (coefficient_functional_equation α hq m)
    rw [sum_congr rfl fun k hk => by
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))], ← sum_mul, ← hfe, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl hm]
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hN,
    ↓reduceIte, pow_zero]

/-- Rewriting `(n + 1) ^ α / (n + 1) ^ s` as `n ^ α h ^ s (1 + h) ^ (α - s)` with `h = 1 / n`. -/
theorem natCast_succ_cpow_mul_div {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (s : ℕ) (c : ℂ) :
    ((n + 1 : ℕ) : ℂ) ^ (α : ℂ) * (c / ((n + 1 : ℕ) : ℂ) ^ s) =
      (n : ℂ) ^ (α : ℂ) * (c * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s *
        (((1 + 1 / (n : ℝ)) ^ (α - s) : ℝ) : ℂ)) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ (α - s) = (1 + 1 / (n : ℝ)) ^ α / (1 + 1 / (n : ℝ)) ^ s := by
    rw [Real.rpow_sub (by positivity), Real.rpow_natCast]
  have h2 : ((n : ℝ) + 1) ^ α = (n : ℝ) ^ α * (1 + 1 / (n : ℝ)) ^ α := by
    rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
  have h3 : ((n + 1 : ℕ) : ℂ) ^ (α : ℂ) = ((((n : ℝ) + 1) ^ α : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; ring
  have h4 : (n : ℂ) ^ (α : ℂ) = (((n : ℝ) ^ α : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
  rw [h3, h4, h1, h2]
  push_cast
  field_simp
  rw [div_pow, one_div_pow]
  field_simp

/-- The binomial remainder of order `N - s` at `h = 1 / n`. -/
@[expose] def binomialRemainder (α : ℝ) (N s n : ℕ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ (α - s) -
    ∑ j ∈ range (N - s), Ring.choose (α - s) j * (1 / (n : ℝ)) ^ j

/-- The defining formula of the binomial remainder. -/
theorem binomialRemainder_def (α : ℝ) (N s n : ℕ) : binomialRemainder α N s n =
    (1 + 1 / (n : ℝ)) ^ (α - s) -
      ∑ j ∈ range (N - s), Ring.choose (α - s) j * (1 / (n : ℝ)) ^ j := rfl

/-- One step of the tail polynomial matches one term `q ^ n n ^ α` of the partial sums, up to
the binomial remainders. -/
theorem tail_succ_sub_tail (α : ℝ) {q : ℂ} (hq : q ≠ 1) {N : ℕ} (hN : 0 < N) {n : ℕ}
    (hn : 1 ≤ n) :
    tail α q N (n + 1) - tail α q N n - q ^ n * (n : ℂ) ^ (α : ℂ) =
      q ^ n * (n : ℂ) ^ (α : ℂ) * ∑ s ∈ range N, q * coefficient α q s *
        ((1 / (n : ℝ) : ℝ) : ℂ) ^ s * (binomialRemainder α N s n : ℂ) := by
  set h : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ)
  have key := sum_mul_sum_choose α hq hN h
  set SE := ∑ s ∈ range N, coefficient α q s * h ^ s * (binomialRemainder α N s n : ℂ)
  set SP := ∑ s ∈ range N, coefficient α q s * h ^ s *
    ∑ j ∈ range (N - s), (Ring.choose (α - s) j : ℝ) * h ^ j
  set S0 := ∑ s ∈ range N, coefficient α q s * h ^ s
  have hkey : q * SP = S0 + 1 := by
    rw [← key, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hsucc : ∑ s ∈ range N, ((n + 1 : ℕ) : ℂ) ^ (α : ℂ) *
      (coefficient α q s / ((n + 1 : ℕ) : ℂ) ^ s) = (n : ℂ) ^ (α : ℂ) * (SE + SP) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [natCast_succ_cpow_mul_div hn, binomialRemainder]
    simp only [h, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hzero : ∑ s ∈ range N, coefficient α q s / (n : ℂ) ^ s = S0 :=
    sum_congr rfl fun s _ => by
      simp only [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, div_pow,
        one_pow, div_eq_mul_one_div (coefficient α q s)]
  have hE : ∑ s ∈ range N, q * coefficient α q s * h ^ s * (binomialRemainder α N s n : ℂ) =
      q * SE := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [tail_def, tail_def, hE, hzero, mul_assoc (q ^ (n + 1)), mul_sum, hsucc]
  linear_combination q ^ n * (n : ℂ) ^ (α : ℂ) * hkey

/-- The one-step defect of the tail polynomial of length `N ≥ 1` is `O(n ^ (α - N))`. -/
theorem isBigO_tail_succ_sub_tail (α : ℝ) {q : ℂ} (hnorm : ‖q‖ = 1) (hq : q ≠ 1) {N : ℕ}
    (hN : 0 < N) :
    (fun n : ℕ => tail α q N (n + 1) - tail α q N n - q ^ n * (n : ℂ) ^ (α : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (α - N) := by
  have hE : ∀ s ∈ range N, (fun n : ℕ => q * coefficient α q s *
      ((1 / (n : ℝ) : ℝ) : ℂ) ^ s * (binomialRemainder α N s n : ℂ)) =O[atTop]
        fun n : ℕ => (1 / (n : ℝ)) ^ N := by
    intro s hs
    have hsN : s ≤ N := (mem_range.mp hs).le
    have h1 : (fun n : ℕ => (binomialRemainder α N s n : ℂ)) =O[atTop]
        fun n : ℕ => (1 / (n : ℝ)) ^ (N - s) := by
      refine isBigO_norm_left.mp ?_
      simpa only [Complex.norm_real, binomialRemainder] using
        (isBigO_one_add_inv_rpow_sub_sum (α - s) (N - s)).norm_left
    have h2 : (fun n : ℕ => q * coefficient α q s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) =O[atTop]
        fun n : ℕ => (1 / (n : ℝ)) ^ s :=
      IsBigO.of_bound ‖q * coefficient α q s‖ (Eventually.of_forall fun n => by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_pow])
    refine (h2.mul h1).congr_right fun n => ?_
    rw [← pow_add, Nat.add_sub_cancel' hsN]
  have hpre : (fun n : ℕ => q ^ n * (n : ℂ) ^ (α : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ α :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [norm_mul, norm_pow, hnorm, one_pow, one_mul, Complex.norm_natCast_cpow_of_pos
        (by omega), Complex.ofReal_re, one_mul, Real.norm_of_nonneg (by positivity)])
  refine ((hpre.mul (IsBigO.sum hE)).congr' ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_apply, tail_succ_sub_tail α hq hN hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_sub_natCast hx.ne', one_div_pow, mul_one_div]

/-- One step of the oscillatory partial sums. -/
theorem partialSum_succ (α : ℝ) (q : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    partialSum α q (n + 1) = partialSum α q n + q ^ n * (n : ℂ) ^ (α : ℂ) := by
  rw [partialSum_def, partialSum_def, sum_Ico_succ_top hn]

/-- Two tail polynomials of lengths `N₁ ≤ N₂` differ by `O(n ^ (α - N₁))`. -/
theorem isBigO_tail_sub_tail (α : ℝ) (q : ℂ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (hnorm : ‖q‖ = 1) :
    (fun n : ℕ => tail α q N₂ n - tail α q N₁ n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - N₁) := by
  refine IsBigO.of_bound (∑ s ∈ Ico N₁ N₂, ‖coefficient α q s‖) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  rw [tail_def, tail_def, ← mul_sub, ← sum_range_add_sum_Ico _ hN, add_sub_cancel_left,
    norm_mul, norm_mul, norm_pow, hnorm, one_pow, one_mul,
    Complex.norm_natCast_cpow_of_pos (by omega), Complex.ofReal_re,
    Real.norm_of_nonneg (by positivity), mul_comm, sum_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  have hs' : N₁ ≤ s := (mem_Ico.mp hs).1
  rw [norm_div, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  rw [← Real.rpow_natCast, ← Real.rpow_sub hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [(Nat.cast_le (α := ℝ)).mpr hs'])

/-- The defect of the truncated tail against one step of the partial sums. -/
@[expose] def tailDefect (α : ℝ) (q : ℂ) (N k : ℕ) : ℂ :=
  tail α q N (k + 1) - tail α q N k - q ^ k * (k : ℂ) ^ (α : ℂ)

/-- The defining formula of the one-step tail defect. -/
theorem tailDefect_def (α : ℝ) (q : ℂ) (N k : ℕ) : tailDefect α q N k =
    tail α q N (k + 1) - tail α q N k - q ^ k * (k : ℂ) ^ (α : ℂ) := rfl

/-- When `α - N < -1`, the regularized partial sums converge, and their distance to the
limit is the tail sum of the one-step defects. -/
theorem exists_tendsto_sub_tail_eq_tsum (α : ℝ) {q : ℂ} (hnorm : ‖q‖ = 1) (hq : q ≠ 1)
    {N : ℕ} (hN : 0 < N) (hαN : α - N < -1) :
    ∃ L, Tendsto (fun n : ℕ => partialSum α q n - tail α q N n) atTop (𝓝 L) ∧
      ∀ n, 1 ≤ n → partialSum α q n - tail α q N n - L =
        ∑' k, tailDefect α q N (k + n) := by
  have hD : Summable (tailDefect α q N) :=
    summable_of_isBigO_nat (Real.summable_nat_rpow.mpr hαN)
      (isBigO_tail_succ_sub_tail α hnorm hq hN)
  have hrec : ∀ n, 1 ≤ n → partialSum α q n - tail α q N n =
      partialSum α q 1 - tail α q N 1 + tailDefect α q N 0 -
        ∑ k ∈ range n, tailDefect α q N k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hDn : tailDefect α q N n =
          tail α q N (n + 1) - tail α q N n - q ^ n * (n : ℂ) ^ (α : ℂ) := rfl
      rw [sum_range_succ, partialSum_succ α q hn]
      linear_combination ih + hDn
  refine ⟨partialSum α q 1 - tail α q N 1 + tailDefect α q N 0 - ∑' k, tailDefect α q N k,
    ?_, fun n hn => ?_⟩
  · refine (tendsto_const_nhds.sub hD.hasSum.tendsto_sum_nat).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hrec n hn).symm
  · rw [hrec n hn, ← hD.sum_add_tsum_nat_add n]
    ring

/-- Tail sums of the one-step defects of a long enough tail polynomial are
`O(n ^ (α - N))`. -/
theorem isBigO_tsum_tailDefect (α : ℝ) {q : ℂ} (hnorm : ‖q‖ = 1) (hq : q ≠ 1) {N N' : ℕ}
    (hN' : 0 < N') (hm : α - N' + 2 ≤ min (α - N) 0) :
    (fun n : ℕ => ∑' k, tailDefect α q N' (k + n)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (α - N) := by
  set m := min (α - N) 0
  obtain ⟨C, hC, hCb⟩ := (isBigO_tail_succ_sub_tail α hnorm hq hN').exists_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hCb.bound
  have hZ : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  refine IsBigO.of_bound (C * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max K₀ 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk : ∀ k : ℕ, ‖tailDefect α q N' (k + n)‖ ≤ C * (n : ℝ) ^ m * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    intro k
    have hkn : (n : ℝ) ≤ ((k + n : ℕ) : ℝ) := by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    have hk1 : (k : ℝ) + 1 ≤ ((k + n : ℕ) : ℝ) := by push_cast; linarith
    have hpos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by linarith
    refine (hK₀ (k + n) (by omega)).trans ?_
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    gcongr
    calc ((k + n : ℕ) : ℝ) ^ (α - N') = ((k + n : ℕ) : ℝ) ^ (α - N' + 2) *
          ((k + n : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hpos]; ring_nf
      _ ≤ (n : ℝ) ^ m * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
        gcongr ?_ * ?_
        · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith) hm).trans
            (Real.rpow_le_rpow_of_nonpos hn0 hkn (min_le_right _ _)))
        · exact Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by norm_num)
  have hS : Summable fun k : ℕ => C * (n : ℝ) ^ m * ((k : ℝ) + 1) ^ (-2 : ℝ) := hZ.mul_left _
  have hSn : Summable fun k : ℕ => ‖tailDefect α q N' (k + n)‖ :=
    hS.of_nonneg_of_le (fun _ => norm_nonneg _) hk
  calc ‖∑' k, tailDefect α q N' (k + n)‖ ≤ ∑' k, ‖tailDefect α q N' (k + n)‖ :=
        norm_tsum_le_tsum_norm hSn
    _ ≤ ∑' k : ℕ, C * (n : ℝ) ^ m * ((k : ℝ) + 1) ^ (-2 : ℝ) := hSn.tsum_le_tsum hk hS
    _ = C * (n : ℝ) ^ m * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ) := tsum_mul_left
    _ ≤ (C * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ)) * ‖(n : ℝ) ^ (α - N)‖ := by
        rw [Real.norm_of_nonneg (by positivity), mul_right_comm]
        gcongr
        exact min_le_left _ _

/-- The chosen regularizing limit exists on the unit circle away from one.
Olver, Chapter 8, §5, pp. 295–299. -/
theorem tendsto_sub_tail (α : ℝ) {q : ℂ} (hnorm : ‖q‖ = 1) (hq : q ≠ 1) :
    Tendsto (fun n : ℕ => partialSum α q n - tail α q (⌈max α 0⌉₊ + 2) n)
      atTop (𝓝 (constant α q)) := by
  have hα : α - ((⌈max α 0⌉₊ + 2 : ℕ) : ℝ) < -1 := by
    have h1 := Nat.le_ceil (max α 0)
    have h2 := le_max_left α 0
    push_cast
    linarith
  obtain ⟨L, hL, -⟩ := exists_tendsto_sub_tail_eq_tsum α hnorm hq (by omega) hα
  rwa [constant_def, hL.limUnder_eq]

/-- Every finite truncation has its actual inverse-power error, with the same
constant for all orders. Olver, Chapter 8, §5, pp. 295–299. -/
theorem isBigO_sub_constant_sub_tail (α : ℝ) {q : ℂ}
    (hnorm : ‖q‖ = 1) (hq : q ≠ 1) (N : ℕ) :
    (fun n : ℕ => partialSum α q n - constant α q - tail α q N n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (α - N)) := by
  set N₀ := ⌈max α 0⌉₊ + 2
  have hN₀ : α + 2 ≤ (N₀ : ℝ) := by
    have h1 := Nat.le_ceil (max α 0)
    have h2 := le_max_left α 0
    simp only [N₀]; push_cast; linarith
  have hα : α - ((N + N₀ : ℕ) : ℝ) < -1 := by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  obtain ⟨L, hL, hrep⟩ := exists_tendsto_sub_tail_eq_tsum α hnorm hq (by omega) hα
  have h0 : Tendsto (fun n : ℕ => tail α q (N + N₀) n - tail α q N₀ n) atTop (𝓝 0) :=
    (isBigO_tail_sub_tail α q (by omega) hnorm).trans_tendsto
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - N₀))).comp tendsto_natCast_atTop_atTop
        |>.congr fun n => by simp only [Function.comp_apply, neg_neg])
  have hc : L = constant α q := by
    refine tendsto_nhds_unique ?_ (tendsto_sub_tail α hnorm hq)
    simpa only [add_zero, sub_add_sub_cancel] using hL.add h0
  have hm : α - ((N + N₀ : ℕ) : ℝ) + 2 ≤ min (α - N) 0 := by
    have h2 : (2 : ℝ) ≤ N₀ := by exact_mod_cast (by omega : 2 ≤ N₀)
    push_cast
    exact le_min (by linarith) (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
  refine ((isBigO_tsum_tailDefect α hnorm hq (by omega) hm).add
    (isBigO_tail_sub_tail α q (by omega : N ≤ N + N₀) hnorm)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← hrep n hn, hc]
  ring

/-- Geometric partial sums on the unit circle away from one are bounded by `2 / ‖q - 1‖`. -/
theorem norm_sum_range_pow_succ_le {q : ℂ} (hnorm : ‖q‖ = 1) (hq : q ≠ 1) (m : ℕ) :
    ‖∑ i ∈ range m, q ^ (i + 1)‖ ≤ 2 / ‖q - 1‖ := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  simp_rw [pow_succ, ← sum_mul, geom_sum_eq hq m]
  rw [norm_mul, hnorm, mul_one, norm_div]
  gcongr
  calc ‖q ^ m - 1‖ ≤ ‖q ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hnorm, one_pow, norm_one]; norm_num

/-- The oscillatory partial sum as a Dirichlet-test sum with real weights `(i + 1) ^ α`. -/
theorem partialSum_succ_eq (α : ℝ) (q : ℂ) (m : ℕ) :
    partialSum α q (m + 1) =
      ∑ i ∈ range m, (((i : ℝ) + 1) ^ α) • q ^ (i + 1) := by
  rw [partialSum_def, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.real_smul, Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- For negative powers the regularized constant equals the ordinary Dirichlet
limit, with the natural order retained. Olver, Chapter 8, §5, pp. 295–299. -/
theorem tendsto_partialSum {α : ℝ} (hα : α < 0) {q : ℂ}
    (hnorm : ‖q‖ = 1) (hq : q ≠ 1) :
    Tendsto (partialSum α q) atTop (𝓝 (constant α q)) := by
  have hanti : Antitone fun i : ℕ => ((i : ℝ) + 1) ^ α := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hα.le
  have h0 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ α) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [neg_neg, Function.comp_def] using this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0
      (norm_sum_range_pow_succ_le hnorm hq))
  have hP : Tendsto (partialSum α q) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [partialSum_succ_eq] using hL
  have htail : Tendsto (fun n : ℕ => tail α q (⌈max α 0⌉₊ + 2) n) atTop (𝓝 0) := by
    set C := ∑ s ∈ range (⌈max α 0⌉₊ + 2), ‖coefficient α q s‖
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α * C) atTop (𝓝 0) := by
      simpa only [neg_neg, zero_mul, Function.comp_def] using
        ((tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop).mul_const C
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [tail_def, norm_mul, norm_mul, norm_pow, hnorm, one_pow, one_mul,
      Complex.norm_natCast_cpow_of_pos (by omega), Complex.ofReal_re]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast hn))
  have hc : constant α q = L := by
    rw [constant_def]
    simpa only [sub_zero] using (hP.sub htail).limUnder_eq
  rwa [hc]

end Complex.OscillatoryPowerSum
