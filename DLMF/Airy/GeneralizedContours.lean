/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.GeneralizedContours.ReidIntegrals
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Reid's generalized Airy integrals: finite parts and connection formulas (DLMF §9.13(ii))

The Hadamard finite part of Reid's ray integrals `B_k(z, p)` for `p > 0`, through the Taylor
remainder of `e^{zu-u³/3}`, and the connection formulas DLMF 9.13.35–9.13.37. The functions
and their differential and difference equations are in
`DLMF.Airy.GeneralizedContours.ReidIntegrals`.

## Main definitions

* `reidTaylorTail`, `reidFinitePartH`: the Taylor remainder and the finite-part correction.

## Main results

* `reidAiryB_one_sub_reidAiryB_two_eq_reidAiryA_zero`,
  `reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_add`,
  `reidAiryB_zero_sub_reidAiryB_one_eq_reidAiryA_two`: the
  connection formulas DLMF 9.13.35–9.13.37, the second in corrected form.

## Implementation notes

DLMF 9.13.36 as printed is false for `p ≥ 1` whenever `B₀(z, p) ≠ 0`, whatever
regularization of the divergent ray integrals is used
(`reidAiryB_two_sub_reidAiryB_zero_ne_reidAiryA_one_at_one`); with
the finite-part `B_k` the correct relation carries the residue term `2πi B₀(z, p)`, and it
reduces to the printed form for `p ≤ 0`
(`reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_of_nonpos`).
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology Nat
namespace DLMF.Airy

/-- Summing a function supported on multiples of three over `range (n + 1)`. -/
theorem sum_range_ite_three_dvd {M : Type*} [AddCommMonoid M] (h : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if 3 ∣ k then h k else 0) =
      ∑ i ∈ Finset.range (n / 3 + 1), h (3 * i) := by
  rw [← Finset.sum_filter]
  have : (Finset.range (n + 1)).filter (fun k => 3 ∣ k) =
      (Finset.range (n / 3 + 1)).map ⟨fun i => 3 * i, mul_right_injective₀ three_ne_zero⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, dvd_mul_right 3 i⟩
  rw [this, Finset.sum_map]
  rfl

/-- The Taylor expansion `e^{zu-u³/3} = ∑ c_j u^j` with the Reid coefficients, with
absolute convergence. -/
theorem hasSum_reidTaylorCoeff' (z u : ℂ) :
    Summable (fun j : ℕ => ‖reidTaylorCoeff z j * u ^ j‖) ∧
      HasSum (fun j : ℕ => reidTaylorCoeff z j * u ^ j) (exp (z * u - u ^ 3 / 3)) := by
  set f : ℕ → ℂ := fun a => (z * u) ^ a / a.factorial
  set g : ℕ → ℂ := fun m => if 3 ∣ m then (-(u ^ 3 / 3)) ^ (m / 3) / (m / 3).factorial else 0
  have hinj : Function.Injective (fun k : ℕ => 3 * k) := mul_right_injective₀ three_ne_zero
  have hg0 : ∀ m ∉ Set.range (fun k : ℕ => 3 * k), g m = 0 := by
    intro m hm
    simp only [g]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h; exact absurd ⟨k, rfl⟩ hm
    · rfl
  have hgcomp : g ∘ (fun k : ℕ => 3 * k) = fun k => (-(u ^ 3 / 3)) ^ k / k.factorial := by
    funext k; simp [g]
  have hfs : HasSum f (exp (z * u)) := by
    simpa [f, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * u)
  have hgs : HasSum g (exp (-(u ^ 3 / 3))) := by
    rw [← hinj.hasSum_iff hg0, hgcomp]
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-(u ^ 3 / 3))
  have hfn : Summable fun a => ‖f a‖ := by
    simpa [f, norm_div, norm_pow] using Real.summable_pow_div_factorial ‖z * u‖
  have hgn : Summable fun m => ‖g m‖ := by
    have h0 : ∀ m ∉ Set.range (fun k : ℕ => 3 * k), ‖g m‖ = 0 := fun m hm => by simp [hg0 m hm]
    rw [← hinj.summable_iff h0]
    have : (fun m => ‖g m‖) ∘ (fun k : ℕ => 3 * k) = fun k => ‖-(u ^ 3 / 3)‖ ^ k / k.factorial := by
      funext k; simp [g, norm_pow]
    rw [this]
    exact Real.summable_pow_div_factorial _
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgn hfn
  have hsumn := summable_norm_sum_mul_antidiagonal_of_summable_norm hgn hfn
  have hsum := hsumn.of_norm
  rw [hgs.tsum_eq, hfs.tsum_eq] at hprod
  have hval : (fun n => ∑ kl ∈ Finset.antidiagonal n, g kl.1 * f kl.2) =
      fun n => reidTaylorCoeff z n * u ^ n := by
    funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g i * f j)]
    simp only [g, ite_mul, zero_mul]
    rw [sum_range_ite_three_dvd (fun k => (-(u ^ 3 / 3)) ^ (k / 3) / ((k / 3).factorial : ℂ) *
      f (n - k)) n, reidTaylorCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : 3 * i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    simp only [f, Nat.mul_div_cancel_left i (by norm_num : 0 < 3)]
    have hu : u ^ n = (u ^ 3) ^ i * u ^ (n - 3 * i) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hu, mul_pow, neg_pow, div_pow, div_pow]
    field_simp
  refine ⟨?_, ?_⟩
  · exact hsumn.congr fun n => by rw [show (∑ kl ∈ Finset.antidiagonal n, g kl.1 * f kl.2) =
      reidTaylorCoeff z n * u ^ n from congrFun hval n]
  rw [← hval, show z * u - u ^ 3 / 3 = -(u ^ 3 / 3) + z * u by ring, exp_add, hprod]
  exact hsum.hasSum

/-- The Taylor expansion `e^{zu-u³/3} = ∑ c_j u^j` with the Reid coefficients. -/
theorem hasSum_reidTaylorCoeff (z u : ℂ) :
    HasSum (fun j : ℕ => reidTaylorCoeff z j * u ^ j) (exp (z * u - u ^ 3 / 3)) :=
  (hasSum_reidTaylorCoeff' z u).2

/-- The Taylor remainder `(e^{zu-u³/3} - ∑_{j<n} c_j u^j) / u^n`, as an entire power series. -/
@[expose]
def reidTaylorTail (z : ℂ) (n : ℕ) (u : ℂ) : ℂ := ∑' j : ℕ, reidTaylorCoeff z (j + n) * u ^ j

/-- The defining equation of `reidTaylorTail`. -/
theorem reidTaylorTail_def (z : ℂ) (n : ℕ) (u : ℂ) :
    reidTaylorTail z n u = ∑' j : ℕ, reidTaylorCoeff z (j + n) * u ^ j := rfl

/-- The Taylor remainder series has infinite radius. -/
theorem hasFPowerSeriesOnBall_reidTaylorTail (z : ℂ) (n : ℕ) :
    HasFPowerSeriesOnBall (reidTaylorTail z n)
      (FormalMultilinearSeries.ofScalars ℂ fun j => reidTaylorCoeff z (j + n)) 0 ⊤ := by
  have hr : (FormalMultilinearSeries.ofScalars ℂ fun j =>
      reidTaylorCoeff z (j + n)).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    have hs := ((hasSum_reidTaylorCoeff' z (r : ℂ)).1).comp_injective (add_left_injective n)
    have hrpos : (0 : ℝ) < r := by positivity
    have := hs.mul_left ((r : ℝ) ^ n)⁻¹
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_real,
      FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg hrpos.le, pow_add]
    field_simp
  have h := (FormalMultilinearSeries.ofScalars ℂ fun j =>
      reidTaylorCoeff z (j + n)).hasFPowerSeriesOnBall
    (by rw [hr]; simp)
  rw [hr] at h
  have he : (FormalMultilinearSeries.ofScalars ℂ fun j => reidTaylorCoeff z (j + n)).sum =
      reidTaylorTail z n := by
    funext u
    simp only [reidTaylorTail, FormalMultilinearSeries.sum,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [he] at h

/-- The Taylor remainder is entire. -/
theorem differentiable_reidTaylorTail (z : ℂ) (n : ℕ) : Differentiable ℂ (reidTaylorTail z n) :=
  fun u => ((hasFPowerSeriesOnBall_reidTaylorTail z n).analyticAt_of_mem (by simp)).differentiableAt

/-- `u^n · tail(u) = e^{zu-u³/3} - ∑_{j<n} c_j u^j`. -/
theorem pow_mul_reidTaylorTail (z : ℂ) (n : ℕ) (u : ℂ) :
    u ^ n * reidTaylorTail z n u =
      exp (z * u - u ^ 3 / 3) - ∑ j ∈ Finset.range n, reidTaylorCoeff z j * u ^ j := by
  have hs := (hasSum_reidTaylorCoeff z u)
  have h := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at h
  rw [← h, add_sub_cancel_left, reidTaylorTail, ← tsum_mul_left]
  congr 1; funext j; ring

/-- The finite-part segment integral of `B_k` is a difference of primitive values of the
Taylor remainder. -/
theorem reidFinitePart_segment (z : ℂ) {n : ℕ} {G : ℂ → ℂ}
    (hG : ∀ u, HasDerivAt G (reidTaylorTail z n u) u) (θ : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..1, exp (θ * I) * ((t : ℂ) * exp (θ * I)) ^ (-(n : ℂ)) *
        (exp (z * ((t : ℂ) * exp (θ * I)) - ((t : ℂ) * exp (θ * I)) ^ 3 / 3) -
          ∑ j ∈ Finset.range n, reidTaylorCoeff z j * ((t : ℂ) * exp (θ * I)) ^ j) =
      G (exp (θ * I)) - G 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (t * exp (θ * I)))
      (reidTaylorTail z n (t * exp (θ * I)) * exp (θ * I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * exp (θ * I)) (1 * exp (θ * I)) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const _
    exact ((hG _).comp t h1).congr_deriv (by ring)
  have hcont : Continuous fun t : ℝ => reidTaylorTail z n (t * exp (θ * I)) * exp (θ * I) :=
    ((differentiable_reidTaylorTail z n).continuous.comp (by fun_prop)).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable 0 1)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at hFTC
  rw [← hFTC]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  have hu : (t : ℂ) * exp (θ * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr ht.1.ne') (exp_ne_zero _)
  rw [← pow_mul_reidTaylorTail, cpow_neg, cpow_natCast, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero n hu), mul_comm]

/-- The antiderivative along the unit circle of the Reid integrand with `p = m + 1`. -/
@[expose]
def reidFinitePartH (z : ℂ) (m : ℕ) (G : ℂ → ℂ) (θ : ℝ) : ℂ :=
  (∑ j ∈ Finset.range m, reidTaylorCoeff z j * exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) /
      ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) +
    θ * I * reidTaylorCoeff z m + G (exp (θ * I))

/-- Arc integrals of the Reid integrand with `p = m + 1` are differences of `reidFinitePartH`. -/
theorem reidArc_finitePart (z : ℂ) (m : ℕ) {G : ℂ → ℂ}
    (hG : ∀ u, HasDerivAt G (reidTaylorTail z (m + 1) u) u) (α β : ℝ) :
    reidArc z ((m + 1 : ℕ) : ℂ) α β = reidFinitePartH z m G β - reidFinitePartH z m G α := by
  have hw : ∀ j ∈ Finset.range m, ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro j hj h
    have hj' := Finset.mem_range.mp hj
    have : ((j + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
      push_cast at h ⊢; linear_combination h
    have := Nat.cast_injective this
    omega
  have hd : ∀ θ : ℝ, HasDerivAt (reidFinitePartH z m G)
      (I * exp (θ * I) * reidKernel z ((m + 1 : ℕ) : ℂ) (θ * I)) θ := by
    intro θ
    have hexp : ∀ w : ℂ,
        HasDerivAt (fun θ : ℝ => exp (θ * I * w)) (exp (θ * I * w) * (1 * I * w)) θ :=
      fun w => ((((hasDerivAt_id θ).ofReal_comp).mul_const I).mul_const w).cexp
    have h1 : HasDerivAt (fun θ : ℝ => ∑ j ∈ Finset.range m, reidTaylorCoeff z j *
        exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) / ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)))
        (∑ j ∈ Finset.range m, reidTaylorCoeff z j *
            (exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) *
          (1 * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)))) / ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) θ :=
      HasDerivAt.fun_sum fun j _ => ((hexp _).const_mul _).div_const _
    have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I * reidTaylorCoeff z m)
        (1 * I * reidTaylorCoeff z m) θ :=
      (((hasDerivAt_id θ).ofReal_comp).mul_const I).mul_const _
    have h3 : HasDerivAt (fun θ : ℝ => G (exp (θ * I)))
        (reidTaylorTail z (m + 1) (exp (θ * I)) * (exp (θ * I) * (1 * I))) θ :=
      (hG _).comp θ (((hasDerivAt_id θ).ofReal_comp).mul_const I).cexp
    refine ((h1.add h2).add h3).congr_deriv ?_
    set v := exp (θ * I)
    have hK : reidKernel z ((m + 1 : ℕ) : ℂ) (θ * I) =
        exp (-((m + 1 : ℕ) : ℂ) * (θ * I)) * exp (z * v - v ^ 3 / 3) := by
      rw [reidKernel, ← exp_add, show exp (3 * (θ * I)) = v ^ 3 by
        rw [← exp_nat_mul]; push_cast; ring_nf]
      congr 1; ring
    have hT := pow_mul_reidTaylorTail z (m + 1) v
    have hT' : exp (z * v - v ^ 3 / 3) = (∑ j ∈ Finset.range (m + 1), reidTaylorCoeff z j * v ^ j) +
        v ^ (m + 1) * reidTaylorTail z (m + 1) v := by linear_combination -hT
    rw [hK, hT', Finset.sum_range_succ]
    have hvj : ∀ j : ℕ, v * exp (-((m + 1 : ℕ) : ℂ) * (θ * I)) * v ^ j =
        exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) := by
      intro j
      simp only [v]; rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; ring
    have hvm : v * exp (-((m + 1 : ℕ) : ℂ) * (θ * I)) * v ^ (m + 1) = v := by
      rw [hvj]; simp only [v]; congr 1; push_cast; ring
    have hvm' : v * exp (-((m + 1 : ℕ) : ℂ) * (θ * I)) * v ^ m = 1 := by
      rw [hvj]; push_cast; ring_nf; exact exp_zero
    have key : ∀ j ∈ Finset.range m, reidTaylorCoeff z j *
        (exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ))) *
            (1 * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)))) /
          ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)) =
        I * (v * exp (-((m + 1 : ℕ) : ℂ) * (θ * I)) * (reidTaylorCoeff z j * v ^ j)) := by
      intro j hj
      calc _ = I * (reidTaylorCoeff z j * exp (θ * I * ((j : ℂ) + 1 - ((m + 1 : ℕ) : ℂ)))) := by
            field_simp [hw j hj]
            exact mul_div_cancel_right₀ _ (hw j hj)
        _ = _ := by rw [← hvj j]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination -(I * reidTaylorCoeff z m) * hvm' -
      (I * reidTaylorTail z (m + 1) v) * hvm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((continuous_reidArc_integrand z _).intervalIntegrable _ _)

/-- For `p = m + 1 ≥ 1`, the finite-part `B_k` in terms of the primitive `G` of the Taylor
remainder. -/
theorem reidAiryB_succ_eq (k : Fin 3) (z : ℂ) (m : ℕ) {G : ℂ → ℂ}
    (hG : ∀ u, HasDerivAt G (reidTaylorTail z (m + 1) u) u) :
    reidAiryB k z ((m + 1 : ℕ) : ℤ) = reidRay z ((m + 1 : ℕ) : ℂ) (2 * k.val * π / 3) 1 +
      reidFinitePartH z m G (2 * k.val * π / 3) - G 0 := by
  have hp : ¬ (((m + 1 : ℕ) : ℤ) ≤ 0) := by omega
  have hn : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by simp
  simp only [reidAiryB, hp, ↓reduceIte, hn, Int.cast_natCast]
  rw [reidFinitePart_segment z hG, reidFinitePartH, show m + 1 - 1 = m by omega]
  ring

/-- `B_j - B_k` is the Reid contour from angle `θ_k` to `θ_j`, for every integer `p`. -/
theorem reidAiryB_sub_eq_reidContour (j k : Fin 3) (z : ℂ) (p : ℤ) :
    reidAiryB j z p - reidAiryB k z p =
      reidContour z p (2 * k.val * π / 3) (2 * j.val * π / 3) := by
  have hj : exp (3 * (((2 * j.val * π / 3 : ℝ) : ℂ) * I)) = 1 := exp_three_reidAiryB_angle j
  have hk : exp (3 * (((2 * k.val * π / 3 : ℝ) : ℂ) * I)) = 1 := exp_three_reidAiryB_angle k
  rcases le_or_gt p 0 with hp | hp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, p = -(n : ℤ) := ⟨(-p).toNat, by omega⟩
    subst hn
    rw [reidAiryB_ordinary_ray j z hp, reidAiryB_ordinary_ray k z hp]
    push_cast
    rw [reidContour_neg_nat_eq hk hj]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, p = ((m + 1 : ℕ) : ℤ) := ⟨p.toNat - 1, by omega⟩
    subst hm
    obtain ⟨G, hG⟩ := (differentiable_reidTaylorTail z (m + 1)).isExactOn_univ
    have hG' : ∀ u, HasDerivAt G (reidTaylorTail z (m + 1) u) u := fun u => hG u (mem_univ u)
    rw [reidAiryB_succ_eq j z m hG', reidAiryB_succ_eq k z m hG', reidContour]
    simp only [Int.cast_natCast]
    rw [reidArc_finitePart z m hG' _ _]
    ring

/-- The correct form of 9.13.36 for the finite-part `B_k`: the branch of the logarithm on the
ray `θ = 0` contributes the closed-contour term `B₀`. -/
theorem reidAiryB_two_sub_zero (z : ℂ) (p : ℤ) :
    reidAiryB 2 z p - reidAiryB 0 z p =
      2 * π * I * reidAiryA 1 z p + 2 * π * I * reidAiryB0 z p := by
  rw [reidAiryB_sub_eq_reidContour]
  simp only [reidAiryA, reidAiryB0, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_pos; simp [Real.pi_ne_zero, I_ne_zero]
  rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi]
  have h := reidArc_add_adjacent z p 0 (2 * π) (4 * π / 3)
  simp only [reidContour, Nat.cast_zero, mul_zero, zero_mul, zero_div, Nat.cast_ofNat]
  rw [reidRay_two_pi, show 2 * (2 : ℝ) * π / 3 = 4 * π / 3 by ring, ← h]
  ring

/-- The closed Reid contour with `p = 1` gives `B₀(z,1) = 1`. -/
lemma reidAiryB0_one (z : ℂ) : reidAiryB0 z 1 = 1 := by
  obtain ⟨G, hG⟩ := (differentiable_reidTaylorTail z (0 + 1)).isExactOn_univ
  have hG' : ∀ u, HasDerivAt G (reidTaylorTail z (0 + 1) u) u := fun u => hG u (mem_univ u)
  have h := reidArc_finitePart z 0 hG' 0 (2 * π)
  have hc0 : reidTaylorCoeff z 0 = 1 := by simp [reidTaylorCoeff]
  simp only [reidFinitePartH, Finset.range_zero, Finset.sum_empty, zero_add, hc0, mul_one,
    ofReal_zero, zero_mul, exp_zero] at h
  rw [show exp (((2 * π : ℝ) : ℂ) * I) = 1 by push_cast; exact exp_two_pi_mul_I] at h
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_pos; simp [Real.pi_ne_zero, I_ne_zero]
  rw [reidAiryB0, show ((1 : ℤ) : ℂ) = ((0 + 1 : ℕ) : ℂ) by norm_num, h]
  push_cast
  field_simp
  ring

/-- Evidence that the printed DLMF 9.13.36 fails for the finite-part `B_k` at `p = 1`. -/
theorem reidAiryB_two_sub_reidAiryB_zero_ne_reidAiryA_one_at_one (z : ℂ) :
    reidAiryB 2 z 1 - reidAiryB 0 z 1 ≠ 2 * π * I * reidAiryA 1 z 1 := by
  rw [reidAiryB_two_sub_zero, reidAiryB0_one]
  intro h
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_pos; simp [Real.pi_ne_zero, I_ne_zero]
  push_cast at h
  exact hpi (by linear_combination h)

/-- `B₁(z, p) - B₂(z, p) = 2πi A₀(z, p)` with indices `0, 1, 2` as here (DLMF's
`B₂ - B₃ = 2πi A₁`, 9.13.35). -/
@[dlmf 9.13.E35]
theorem reidAiryB_one_sub_reidAiryB_two_eq_reidAiryA_zero (z : ℂ) (p : ℤ) :
    reidAiryB 1 z p - reidAiryB 2 z p = 2 * π * I * reidAiryA 0 z p := by
  rw [reidAiryB_sub_eq_reidContour]
  simp only [reidAiryA, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_pos; simp [Real.pi_ne_zero, I_ne_zero]
  rw [mul_div_cancel₀ _ hpi]
  congr 1 <;> push_cast <;> ring

/-- `B₀(z, p) - B₁(z, p) = 2πi A₂(z, p)` with indices `0, 1, 2` as here (DLMF's
`B₁ - B₂ = 2πi A₃`, 9.13.37). -/
@[dlmf 9.13.E37]
theorem reidAiryB_zero_sub_reidAiryB_one_eq_reidAiryA_two (z : ℂ) (p : ℤ) :
    reidAiryB 0 z p - reidAiryB 1 z p = 2 * π * I * reidAiryA 2 z p := by
  rw [reidAiryB_sub_eq_reidContour]
  simp only [reidAiryA, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_pos; simp [Real.pi_ne_zero, I_ne_zero]
  rw [mul_div_cancel₀ _ hpi]
  congr 1 <;> push_cast <;> ring

/-- `B₀(z,p) = 0` for `p ≤ 0`: the integrand `t^{-p} e^{zt-t³/3}` is entire. Extends the
`p = 0` case of DLMF 9.13.30. -/
lemma reidAiryB0_of_nonpos (z : ℂ) {p : ℤ} (hp : p ≤ 0) : reidAiryB0 z p = 0 := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hp
  have hd : Differentiable ℂ (fun t : ℂ => t ^ n * exp (z * t - t ^ 3 / 3)) := by fun_prop
  have h := (hd.diffContOnCl (s := Metric.ball (0 : ℂ) 1)).circleIntegral_eq_zero zero_le_one
  simp only [circleIntegral, deriv_circleMap, circleMap_zero, ofReal_one, one_mul,
    smul_eq_mul] at h
  simp only [reidAiryB0, reidArc]
  rw [div_eq_zero_iff]; left
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [reidKernel]
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  push_cast; ring_nf

/-- The corrected connection formula `B₂ - B₀ = 2πi (A₁ + B₀(z, p))` (indices `0, 1, 2` as
here; DLMF 9.13.36, corrected).

DLMF prints `B₃ - B₁ = 2πi A₂` for all integer `p`. That is false for `p ≥ 1` whenever
`B₀(z,p) ≠ 0`, whatever regularization of the divergent ray integrals 9.13.27 is used:
adding 9.13.35–9.13.37 and using 9.13.34 gives `0 = -2πi B₀(z,p)`, and `B₀(z,1) = 1`
(see `reidAiryB_two_sub_reidAiryB_zero_ne_reidAiryA_one_at_one`). With the project's finite-part
`B_k`, 9.13.35 and
9.13.37 hold for all `p`, and the third relation carries the residue term `2πi B₀(z,p)`.
It reduces to the printed form for `p ≤ 0`
(`reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_of_nonpos`).
DLMF's `B₁, B₂, B₃, A₁, A₂, A₃` are `reidAiryB 0, 1, 2` and `reidAiryA 0, 1, 2` here. -/
@[dlmf 9.13.E36]
theorem reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_add (z : ℂ) (p : ℤ) :
    reidAiryB 2 z p - reidAiryB 0 z p = 2 * π * I * (reidAiryA 1 z p + reidAiryB0 z p) := by
  linear_combination (-1 : ℂ) * reidAiryB_one_sub_reidAiryB_two_eq_reidAiryA_zero z p -
      reidAiryB_zero_sub_reidAiryB_one_eq_reidAiryA_two z p -
    2 * π * I * reidAiry_connection_sum z p

/-- DLMF 9.13.36 as printed, in its range of validity `p ≤ 0`, where the ray integrals
9.13.27 converge as ordinary integrals. -/
theorem reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_of_nonpos (z : ℂ) {p : ℤ} (hp : p ≤ 0) :
    reidAiryB 2 z p - reidAiryB 0 z p = 2 * π * I * reidAiryA 1 z p := by
  rw [reidAiryB_two_sub_reidAiryB_zero_eq_reidAiryA_one_add, reidAiryB0_of_nonpos z hp, add_zero]

end DLMF.Airy
