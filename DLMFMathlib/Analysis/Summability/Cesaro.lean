/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Inclusion theorems for Cesàro and Abel summation

Andrews, Askey and Roy, *Special Functions*, Appendix B, Theorems B.1.1–B.1.2
and §B.2. Ordered partial sums,
instead of unconditional `HasSum`, express convergence of the original series.
The statements use Mathlib sums and filters without a duplicate summability predicate.
-/

public section

open Filter Finset
open scoped Topology

namespace Complex

/-- Abel's tail bound: if the tails `r k` of a series have norm at most `ε` from `m` on,
then the partial power sums from `m` to `n` at a point of `[0, 1]` have norm at most `2ε`. -/
theorem norm_sum_Ico_mul_pow_le {a r : ℕ → ℂ} {ε x : ℝ} {m : ℕ}
    (hr : ∀ k, r k - r (k + 1) = a k) (hε : ∀ k, m ≤ k → ‖r k‖ ≤ ε)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, a i * (x : ℂ) ^ i‖ ≤ 2 * ε := by
  have key : ∀ n, m ≤ n →
      ‖∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n‖ ≤ ε * (2 * x ^ m - x ^ n) := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty, zero_add, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx0]
      nlinarith [hε m le_rfl, pow_nonneg hx0 m]
    | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn, ← hr n]
      have hxn : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1 (Nat.le_succ n)
      have e : ∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + (r n - r (n + 1)) * (x : ℂ) ^ n +
          r (n + 1) * (x : ℂ) ^ (n + 1) = (∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n)
            - r (n + 1) * (((x ^ n - x ^ (n + 1) : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [hε (n + 1) (by omega), norm_nonneg (r (n + 1))]
  have h1 := key n hmn
  have h2 : ‖r n * (x : ℂ) ^ n‖ ≤ ε * x ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (hε n hmn) (pow_nonneg hx0 n)
  have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε m le_rfl)
  calc _ = ‖(∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n) - r n * (x : ℂ) ^ n‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ε * (2 * x ^ m - x ^ n) + ε * x ^ n := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * ε := by nlinarith

/-- Differencing the coefficients of a summable power series multiplies its sum by `1 - z`. -/
theorem hasSum_mul_pow_of_eq_sub {b c : ℕ → ℂ} {z : ℂ} (hc : Summable fun n => c n * z ^ n)
    (h0 : b 0 = c 0) (hs : ∀ n, b (n + 1) = c (n + 1) - c n) :
    HasSum (fun n => b n * z ^ n) ((1 - z) * ∑' n, c n * z ^ n) := by
  have h1 := hc.hasSum
  have h2 : HasSum (fun n => c (n + 1) * z ^ (n + 1))
      ((∑' n, c n * z ^ n) - ∑ i ∈ range 1, c i * z ^ i) :=
    (hasSum_nat_add_iff' 1).mpr h1
  have h3 := (h2.sub (h1.mul_left z))
  rw [← hasSum_nat_add_iff' 1]
  convert h3 using 1
  · funext n
    rw [hs, pow_succ]
    ring
  · simp [h0]
    ring

/-- The series `∑ (n + 1) x ^ n` sums to `(1 - x)⁻²` in a normed field. -/
theorem hasSum_succ_mul_geometric {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x : 𝕜} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : 𝕜) + 1) * x ^ n) (((1 - x) ^ 2)⁻¹) := by
  have hx1 : 1 - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    simp [← h] at hx
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hx).add (hasSum_geometric_of_norm_lt_one hx)
    using 1
  · funext n
    ring
  · field_simp
    ring


/-- Cesàro convergence bounds the deviation of the second partial sums from linear growth. -/
theorem exists_norm_sum_sub_le {σ : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ => σ N / (N + 1 : ℂ)) atTop (𝓝 S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, ‖σ n - (n + 1) * S‖ ≤ (n + 1) * ε + K := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨∑ n ∈ range N, ‖σ n - (n + 1) * S‖, sum_nonneg fun _ _ => norm_nonneg _,
    fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have := single_le_sum (f := fun n => ‖σ n - (n + 1) * S‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr hn)
    have : (0 : ℝ) ≤ (n + 1) * ε := by positivity
    linarith
  · have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : σ n - (n + 1) * S = (n + 1 : ℂ) * (σ n / (n + 1 : ℂ) - S) := by
      field_simp
    have hd := (hN n hn).le
    rw [dist_eq_norm] at hd
    rw [e, norm_mul,
      show ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) by exact_mod_cast Complex.norm_natCast (n + 1)]
    have := sum_nonneg (s := range N) fun i _ => norm_nonneg (σ i - (i + 1) * S)
    nlinarith

/-- The Abel mean of a Cesàro-summable series is within `ε + K (1 - x)` of its Cesàro sum. -/
theorem exists_abel_bound_of_tendsto_cesaro {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), a k) / (N + 1 : ℂ)) atTop (𝓝 S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x : ℂ) ^ n) ∧
      ‖∑' n, a n * (x : ℂ) ^ n - S‖ ≤ ε + K * (1 - x) := by
  set s : ℕ → ℂ := fun n => ∑ k ∈ range (n + 1), a k
  set σ : ℕ → ℂ := fun N => ∑ n ∈ range (N + 1), s n
  obtain ⟨K, hK0, hK⟩ := exists_norm_sum_sub_le (σ := σ) h hε
  refine ⟨K, hK0, fun x hx0 hx1 => ?_⟩
  set z : ℂ := (x : ℂ)
  have hz : ‖z‖ = x := by simp [z, Real.norm_of_nonneg hx0]
  have hz1 : ‖z‖ < 1 := hz ▸ hx1
  have hgR : HasSum (fun n : ℕ => ((n + 1) * ε + K) * x ^ n)
      (ε * ((1 - x) ^ 2)⁻¹ + K * (1 - x)⁻¹) := by
    have h1 := (hasSum_succ_mul_geometric (𝕜 := ℝ) (x := x) (by
      rwa [Real.norm_of_nonneg hx0])).mul_left ε
    have h2 := (hasSum_geometric_of_lt_one hx0 hx1).mul_left K
    convert h1.add h2 using 1
    funext n
    ring
  have hdb : ∀ n, ‖(σ n - (n + 1) * S) * z ^ n‖ ≤ ((n + 1) * ε + K) * x ^ n := fun n => by
    rw [norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_right (hK n) (pow_nonneg hx0 n)
  have hd : Summable fun n => (σ n - (n + 1) * S) * z ^ n :=
    Summable.of_norm_bounded hgR.summable hdb
  have hG := hasSum_succ_mul_geometric hz1
  have hσ : HasSum (fun n => σ n * z ^ n)
      (∑' n, (σ n - (n + 1) * S) * z ^ n + S * ((1 - z) ^ 2)⁻¹) := by
    convert hd.hasSum.add (hG.mul_left S) using 1
    funext n
    ring
  have hs := hasSum_mul_pow_of_eq_sub (b := s) hσ.summable (by simp [s, σ])
    (fun n => by simp only [σ, sum_range_succ (n := n + 1)]; ring)
  have ha := hasSum_mul_pow_of_eq_sub (b := a) hs.summable (by simp [s])
    (fun n => by simp only [s, sum_range_succ (n := n + 1)]; ring)
  refine ⟨ha.summable, ?_⟩
  have hz1' : (1 - z) ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [← h0] at hz1
    simp at hz1
  rw [ha.tsum_eq, hs.tsum_eq, hσ.tsum_eq]
  have hb := tsum_of_norm_bounded hgR hdb
  set D := ∑' n, (σ n - (n + 1) * S) * z ^ n
  have e : (1 - z) * ((1 - z) * (D + S * ((1 - z) ^ 2)⁻¹)) - S = (1 - z) ^ 2 * D := by
    field_simp
    ring
  rw [e, norm_mul, norm_pow, show ‖1 - z‖ = 1 - x by
    rw [show (1 - z) = ((1 - x : ℝ) : ℂ) by simp [z], Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]]
  have hx1' : 0 < 1 - x := by linarith
  calc (1 - x) ^ 2 * ‖D‖
      ≤ (1 - x) ^ 2 * (ε * ((1 - x) ^ 2)⁻¹ + K * (1 - x)⁻¹) := by gcongr
    _ = ε + K * (1 - x) := by field_simp [hx1'.ne']

/-- Abel's theorem in its uniform closed-radius form. At the boundary one uses the
ordered series sum, which can differ from the unconditional totalized `tsum`.
Andrews–Askey–Roy, *Special Functions*, Theorem B.1.1, p. 599.
-/
theorem tendstoUniformlyOn_partial_powerSeries_of_tendsto_sum {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 S)) :
    TendstoUniformlyOn (fun N (x : ℝ) => ∑ n ∈ range N, a n * (x : ℂ) ^ n)
      (fun x : ℝ => if x = 1 then S else ∑' n, a n * (x : ℂ) ^ n)
      atTop (Set.Icc (0 : ℝ) 1) := by
  set r : ℕ → ℂ := fun k => S - ∑ n ∈ range k, a n
  have hr : ∀ k, r k - r (k + 1) = a k := fun k => by simp [r, sum_range_succ]
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := S)).sub h
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ ?_
  · rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr0) (ε / 3) (by positivity)
    have hb : ∀ k, N ≤ k → ‖r k‖ ≤ ε / 3 := fun k hk => by
      simpa using (hN k hk).le
    have hmain : ∀ m n, N ≤ m → m ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        dist (∑ i ∈ range m, a i * (x : ℂ) ^ i) (∑ i ∈ range n, a i * (x : ℂ) ^ i) < ε := by
      intro m n hNm hmn x hx
      rw [dist_comm, dist_eq_norm, ← sum_Ico_eq_sub _ hmn]
      have := norm_sum_Ico_mul_pow_le hr (fun k hk => hb k (hNm.trans hk)) hx.1 hx.2 n hmn
      linarith
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hmain m n hm hmn x hx
    · rw [dist_comm]; exact hmain n m hn hnm x hx
  · intro x hx
    by_cases h1 : x = 1
    · simpa [h1] using h
    · simp only [h1, ↓reduceIte]
      have hlt : ‖(x : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
        exact lt_of_le_of_ne hx.2 h1
      exact (summable_powerSeries_of_norm_lt_one h.cauchySeq hlt).hasSum.tendsto_sum_nat

/-- A series summable by the first Cesàro method has the same Abel sum.
Andrews–Askey–Roy, *Special Functions*, Theorem B.1.2, p. 600.
-/
theorem tendsto_tsum_powerSeries_of_tendsto_cesaro {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), a k) / (N + 1 : ℂ)) atTop (𝓝 S)) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n => a n * (x : ℂ) ^ n)) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 S) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨K, -, hK⟩ := exists_abel_bound_of_tendsto_cesaro h one_pos
    exact (hK x hx.1.le hx.2).1
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨K, hK0, hK⟩ := exists_abel_bound_of_tendsto_cesaro h (half_pos hε)
    refine ⟨min 1 (ε / (2 * (K + 1))), by positivity, fun x hx hdx => ?_⟩
    have hx1 : x < 1 := hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hdx
    have hδ1 := min_le_left 1 (ε / (2 * (K + 1)))
    have hδ2 := min_le_right 1 (ε / (2 * (K + 1)))
    have hb := (hK x (by linarith) hx1).2
    rw [dist_eq_norm]
    have h1x : 1 - x < ε / (2 * (K + 1)) := by linarith
    have hKx : K * (1 - x) ≤ (K + 1) * (1 - x) := by nlinarith
    have : (K + 1) * (1 - x) < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h1x
      nlinarith
    linarith

/-- Inclusion of generalized Cesàro methods: increasing a real order greater than `-1`
preserves every sum. Andrews–Askey–Roy, *Special Functions*, §B.2, pp. 602–603.
-/
theorem tendsto_cesaro_order_of_lt {a : ℕ → ℂ} {S : ℂ} {α β : ℝ}
    (hα : -1 < α) (hαβ : α < β)
    (h : Tendsto (fun N : ℕ =>
      (N.factorial : ℂ) / (ascPochhammer ℂ N).eval ((α : ℂ) + 1) *
        ∑ k ∈ range (N + 1),
          (ascPochhammer ℂ (N - k)).eval ((α : ℂ) + 1) /
            (N - k).factorial * a k) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ =>
      (N.factorial : ℂ) / (ascPochhammer ℂ N).eval ((β : ℂ) + 1) *
        ∑ k ∈ range (N + 1),
          (ascPochhammer ℂ (N - k)).eval ((β : ℂ) + 1) /
            (N - k).factorial * a k) atTop (𝓝 S) := by
  sorry

end Complex
