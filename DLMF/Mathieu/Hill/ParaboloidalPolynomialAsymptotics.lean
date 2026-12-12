/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
import DLMF.Mathieu.Hill.InceSpec
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ince polynomials on the imaginary axis (DLMF §28.31(iii))

For `ξ ≠ 0` the top coefficient (that of `cos pz`, resp. `sin pz`) of a nontrivial cosine or
sine Ince polynomial solving Ince's equation 28.31.3 is nonzero: otherwise the coefficient of
the next frequency in the three-term recurrence would be `½ ξ (K - p) A_K ≠ 0` for the
highest nonzero coefficient `A_K`. The recurrence coefficient is read off as the leading
exponential order along the imaginary axis. Consequently, along `z = iy`, `y → ±∞`,
`hc_p^m(z, ξ)` and `hs_p^m(z, ξ)` are nonzero multiples of `exp(-¼ ξ cos 2z) (cos z)^p`.

## Main results

* `coeff_top_ne_zero_of_cos_sum`, `coeff_top_ne_zero_of_sin_sum`: the top coefficient
  is nonzero.
* `paraboloidal_asymptotic_pos_hc_hs`: the first part of `paraboloidal_asymptotic_pos`
  (DLMF §28.31(iii), Asymptotic Behavior, first paragraph, for `hc` and `hs`).
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.Mathieu

/-! ### Exponential orders along the imaginary axis -/

/-- `exp(c y) / exp(N y) → 0` as `y → ∞` when `c < N`. -/
theorem tendsto_exp_mul_div_exp_mul {c N : ℝ} (h : c < N) :
    Tendsto (fun y : ℝ => Real.exp (c * y) / Real.exp (N * y)) atTop (𝓝 0) := by
  have h' : Tendsto (fun y : ℝ => (c - N) * y) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (sub_neg.2 h)
  refine (Real.tendsto_exp_atBot.comp h').congr fun y => ?_
  rw [Function.comp_apply, ← Real.exp_sub]
  ring_nf

/-- `cosh(c y) / exp(N y) → 0` as `y → ∞` when `|c| < N`. -/
theorem tendsto_cosh_mul_div_exp_mul {c N : ℝ} (h : |c| < N) :
    Tendsto (fun y : ℝ => Real.cosh (c * y) / Real.exp (N * y)) atTop (𝓝 0) := by
  have h1 := tendsto_exp_mul_div_exp_mul (lt_of_le_of_lt (le_abs_self c) h)
  have h2 := tendsto_exp_mul_div_exp_mul (lt_of_le_of_lt (neg_le_abs c) h)
  refine ((h1.add h2).div_const 2).congr' (Eventually.of_forall fun y => ?_) |>.trans ?_
  · simp only [Real.cosh_eq]
    ring_nf
  · simp

/-- `sinh(c y) / exp(N y) → 0` as `y → ∞` when `|c| < N`. -/
theorem tendsto_sinh_mul_div_exp_mul {c N : ℝ} (h : |c| < N) :
    Tendsto (fun y : ℝ => Real.sinh (c * y) / Real.exp (N * y)) atTop (𝓝 0) := by
  have h1 := tendsto_exp_mul_div_exp_mul (lt_of_le_of_lt (le_abs_self c) h)
  have h2 := tendsto_exp_mul_div_exp_mul (lt_of_le_of_lt (neg_le_abs c) h)
  refine ((h1.sub h2).div_const 2).congr' (Eventually.of_forall fun y => ?_) |>.trans ?_
  · simp only [Real.sinh_eq]
    ring_nf
  · simp

/-- `cosh(N y) / exp(N y) → ½` and `sinh(N y) / exp(N y) → ½` as `y → ∞` when `0 < N`. -/
theorem tendsto_cosh_sinh_mul_div_exp_self {N : ℝ} (h : 0 < N) :
    Tendsto (fun y : ℝ => Real.cosh (N * y) / Real.exp (N * y)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun y : ℝ => Real.sinh (N * y) / Real.exp (N * y)) atTop (𝓝 (1 / 2)) := by
  have h2 := tendsto_exp_mul_div_exp_mul (show -N < N by linarith)
  have he : ∀ y : ℝ, Real.exp (N * y) / Real.exp (N * y) = 1 := fun y =>
    div_self (Real.exp_pos _).ne'
  constructor
  · refine ((tendsto_const_nhds (x := (1 : ℝ))).add h2 |>.div_const 2).congr'
      (Eventually.of_forall fun y => ?_) |>.trans (by norm_num)
    simp only [Real.cosh_eq, ← he y]
    ring_nf
  · refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h2 |>.div_const 2).congr'
      (Eventually.of_forall fun y => ?_) |>.trans (by norm_num)
    simp only [Real.sinh_eq, ← he y]
    ring_nf

/-- `cos(c · iy)` for real `c`. -/
theorem cos_mul_I_mul_ofReal (c y : ℝ) :
    Complex.cos (c * (I * y)) = (Real.cosh (c * y) : ℂ) := by
  rw [show (c : ℂ) * (I * y) = ((c * y : ℝ) : ℂ) * I by push_cast; ring, Complex.cos_mul_I,
    Complex.ofReal_cosh]

/-- `sin(c · iy)` for real `c`. -/
theorem sin_mul_I_mul_ofReal (c y : ℝ) :
    Complex.sin (c * (I * y)) = (Real.sinh (c * y) : ℂ) * I := by
  rw [show (c : ℂ) * (I * y) = ((c * y : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I,
    Complex.ofReal_sinh]

/-- Complex form of a real limit. -/
theorem tendsto_ofReal_of_tendsto {f : ℝ → ℝ} {r : ℝ} (h : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun y => (f y : ℂ)) atTop (𝓝 (r : ℂ)) :=
  (Complex.continuous_ofReal.tendsto r).comp h

/-- `cos(c · iy) / exp(N y) → 0` when `|c| < N`. -/
theorem tendsto_cos_div_exp_of_abs_lt {c : ℂ} {r N : ℝ} (hc : c = r) (h : |r| < N) :
    Tendsto (fun y : ℝ => Complex.cos (c * (I * y)) / (Real.exp (N * y) : ℂ)) atTop (𝓝 0) := by
  subst hc
  have := tendsto_ofReal_of_tendsto (tendsto_cosh_mul_div_exp_mul h)
  rw [Complex.ofReal_zero] at this
  refine this.congr fun y => ?_
  rw [cos_mul_I_mul_ofReal]
  push_cast
  ring

/-- `sin(c · iy) / exp(N y) → 0` when `|c| < N`. -/
theorem tendsto_sin_div_exp_of_abs_lt {c : ℂ} {r N : ℝ} (hc : c = r) (h : |r| < N) :
    Tendsto (fun y : ℝ => Complex.sin (c * (I * y)) / (Real.exp (N * y) : ℂ)) atTop (𝓝 0) := by
  subst hc
  have := (tendsto_ofReal_of_tendsto (tendsto_sinh_mul_div_exp_mul h)).mul_const I
  rw [Complex.ofReal_zero, zero_mul] at this
  refine this.congr fun y => ?_
  rw [sin_mul_I_mul_ofReal]
  push_cast
  ring

/-- `cos(±N · iy) / exp(N y) → ½` when `0 < N`. -/
theorem tendsto_cos_div_exp_self {c : ℂ} {N : ℝ} (hc : c = N ∨ c = -N) (h : 0 < N) :
    Tendsto (fun y : ℝ => Complex.cos (c * (I * y)) / (Real.exp (N * y) : ℂ)) atTop
      (𝓝 (1 / 2)) := by
  have hN : Tendsto (fun y : ℝ => Complex.cos (N * (I * y)) / (Real.exp (N * y) : ℂ)) atTop
      (𝓝 (1 / 2)) := by
    have := tendsto_ofReal_of_tendsto (tendsto_cosh_sinh_mul_div_exp_self h).1
    push_cast at this
    refine this.congr fun y => ?_
    rw [cos_mul_I_mul_ofReal]
    push_cast
    ring
  obtain rfl | rfl := hc
  · exact hN
  · simpa only [neg_mul, Complex.cos_neg] using hN

/-- `sin(N · iy) / exp(N y) → ½ i` when `0 < N`. -/
theorem tendsto_sin_div_exp_self {c : ℂ} {N : ℝ} (hc : c = N) (h : 0 < N) :
    Tendsto (fun y : ℝ => Complex.sin (c * (I * y)) / (Real.exp (N * y) : ℂ)) atTop
      (𝓝 (1 / 2 * I)) := by
  subst hc
  have := (tendsto_ofReal_of_tendsto (tendsto_cosh_sinh_mul_div_exp_self h).2).mul_const I
  push_cast at this
  refine this.congr fun y => ?_
  rw [sin_mul_I_mul_ofReal]
  push_cast
  ring

/-! ### The three-term relation and the top coefficient -/

/-- Ince's equation for a finite cosine sum, written termwise:
`∑ A_k ((η - k²) cos kz + ½ξ(k - p) cos (k+2)z - ½ξ(k + p) cos (k-2)z) = 0`. -/
theorem cos_sum_ince_identity {p : ℕ} {ξ η : ℂ} {A : ℕ → ℝ} {f : ℂ → ℂ} {K : Finset ℕ}
    (hf : ∀ z, f z = ∑ k ∈ K, (A k : ℂ) * Complex.cos (k * z)) (hs : IsInceSolution ξ η p f)
    (z : ℂ) :
    ∑ k ∈ K, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.cos (k * z) +
      ξ / 2 * ((k : ℂ) - p) * Complex.cos (((k : ℂ) + 2) * z) -
      ξ / 2 * ((k : ℂ) + p) * Complex.cos (((k : ℂ) - 2) * z)) = 0 := by
  have hfun : f = fun z => ∑ k ∈ K, (A k : ℂ) * Complex.cos (k * z) := funext hf
  have hd : ∀ w, HasDerivAt f (∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * Complex.sin (k * w)))) w := by
    intro w
    rw [hfun]
    exact HasDerivAt.fun_sum fun k _ =>
      (((hasDerivAt_id' w).const_mul (k : ℂ)).ccos.const_mul _).congr_deriv (by ring)
  have hdf : deriv f = fun w => ∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * Complex.sin (k * w))) :=
    funext fun w => (hd w).deriv
  have hd2 : HasDerivAt (deriv f)
      (∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * ((k : ℂ) * Complex.cos (k * z))))) z := by
    rw [hdf]
    exact HasDerivAt.fun_sum fun k _ =>
      ((((hasDerivAt_id' z).const_mul (k : ℂ)).csin.const_mul (k : ℂ)).neg.const_mul _).congr_deriv
        (by ring)
  have h := hd2.unique (hs.2 z)
  rw [hdf, hf z] at h
  have hsum : ∑ k ∈ K, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.cos (k * z) +
      ξ / 2 * ((k : ℂ) - p) * Complex.cos (((k : ℂ) + 2) * z) -
      ξ / 2 * ((k : ℂ) + p) * Complex.cos (((k : ℂ) - 2) * z)) =
      ∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * ((k : ℂ) * Complex.cos (k * z)))) +
        ξ * Complex.sin (2 * z) * ∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * Complex.sin (k * z))) +
        (η - p * ξ * Complex.cos (2 * z)) * ∑ k ∈ K, (A k : ℂ) * Complex.cos (k * z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((k : ℂ) + 2) * z = k * z + 2 * z by ring,
      show ((k : ℂ) - 2) * z = k * z - 2 * z by ring, Complex.cos_add, Complex.cos_sub]
    ring
  rw [hsum]
  linear_combination h

/-- Ince's equation for a finite sine sum, written termwise:
`∑ B_k ((η - k²) sin kz + ½ξ(k - p) sin (k+2)z - ½ξ(k + p) sin (k-2)z) = 0`. -/
theorem sin_sum_ince_identity {p : ℕ} {ξ η : ℂ} {A : ℕ → ℝ} {f : ℂ → ℂ} {K : Finset ℕ}
    (hf : ∀ z, f z = ∑ k ∈ K, (A k : ℂ) * Complex.sin (k * z)) (hs : IsInceSolution ξ η p f)
    (z : ℂ) :
    ∑ k ∈ K, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.sin (k * z) +
      ξ / 2 * ((k : ℂ) - p) * Complex.sin (((k : ℂ) + 2) * z) -
      ξ / 2 * ((k : ℂ) + p) * Complex.sin (((k : ℂ) - 2) * z)) = 0 := by
  have hfun : f = fun z => ∑ k ∈ K, (A k : ℂ) * Complex.sin (k * z) := funext hf
  have hd : ∀ w, HasDerivAt f (∑ k ∈ K, (A k : ℂ) * ((k : ℂ) * Complex.cos (k * w))) w := by
    intro w
    rw [hfun]
    exact HasDerivAt.fun_sum fun k _ =>
      (((hasDerivAt_id' w).const_mul (k : ℂ)).csin.const_mul _).congr_deriv (by ring)
  have hdf : deriv f = fun w => ∑ k ∈ K, (A k : ℂ) * ((k : ℂ) * Complex.cos (k * w)) :=
    funext fun w => (hd w).deriv
  have hd2 : HasDerivAt (deriv f)
      (∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * ((k : ℂ) * Complex.sin (k * z))))) z := by
    rw [hdf]
    exact HasDerivAt.fun_sum fun k _ =>
      ((((hasDerivAt_id' z).const_mul (k : ℂ)).ccos.const_mul (k : ℂ)).const_mul _).congr_deriv
        (by ring)
  have h := hd2.unique (hs.2 z)
  rw [hdf, hf z] at h
  have hsum : ∑ k ∈ K, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.sin (k * z) +
      ξ / 2 * ((k : ℂ) - p) * Complex.sin (((k : ℂ) + 2) * z) -
      ξ / 2 * ((k : ℂ) + p) * Complex.sin (((k : ℂ) - 2) * z)) =
      ∑ k ∈ K, (A k : ℂ) * (-((k : ℂ) * ((k : ℂ) * Complex.sin (k * z)))) +
        ξ * Complex.sin (2 * z) * ∑ k ∈ K, (A k : ℂ) * ((k : ℂ) * Complex.cos (k * z)) +
        (η - p * ξ * Complex.cos (2 * z)) * ∑ k ∈ K, (A k : ℂ) * Complex.sin (k * z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((k : ℂ) + 2) * z = k * z + 2 * z by ring,
      show ((k : ℂ) - 2) * z = k * z - 2 * z by ring, Complex.sin_add, Complex.sin_sub]
    ring
  rw [hsum]
  linear_combination h

/-- The limit of one term of `cos_sum_ince_identity` at `z = iy`, divided by `exp((K + 2) y)`,
for `k ≤ K`. -/
theorem tendsto_cos_term {p k K : ℕ} (ξ η a : ℂ) (hk : k ≤ K) :
    Tendsto (fun y : ℝ => a * ((η - (k : ℂ) ^ 2) * Complex.cos (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.cos (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.cos (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop
      (𝓝 (if k = K then a * (ξ / 2 * ((K : ℂ) - p) * (1 / 2) -
        ξ / 2 * ((K : ℂ) + p) * (if K = 0 then 1 / 2 else 0)) else 0)) := by
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 := tendsto_cos_div_exp_of_abs_lt (c := (k : ℂ)) (r := k) (N := K + 2) (by push_cast; rfl)
    (by rw [abs_of_nonneg hk0]; linarith)
  have key : ∀ (L1 L2 L3 : ℂ), Tendsto (fun y : ℝ => Complex.cos (((k : ℂ) + 2) * (I * y)) /
      (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop (𝓝 L2) →
      Tendsto (fun y : ℝ => Complex.cos (((k : ℂ) - 2) * (I * y)) /
      (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop (𝓝 L3) → L1 = a * ((η - (k : ℂ) ^ 2) * 0 +
        ξ / 2 * ((k : ℂ) - p) * L2 - ξ / 2 * ((k : ℂ) + p) * L3) →
      Tendsto (fun y : ℝ => a * ((η - (k : ℂ) ^ 2) * Complex.cos (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.cos (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.cos (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop (𝓝 L1) := by
    intro L1 L2 L3 h2 h3 hL
    rw [hL]
    refine ((((h1.const_mul _).add (h2.const_mul _)).sub (h3.const_mul _)).const_mul a).congr
      fun y => ?_
    ring
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp only [↓reduceIte]
    refine key _ (1 / 2) (if k = 0 then 1 / 2 else 0) (tendsto_cos_div_exp_self
      (Or.inl (by push_cast; rfl)) (by linarith)) ?_ (by ring)
    split_ifs with h0
    · subst h0
      exact tendsto_cos_div_exp_self (Or.inr (by push_cast; ring)) (by norm_num)
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      exact tendsto_cos_div_exp_of_abs_lt (r := k - 2) (by push_cast; rfl)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
  · have hlt' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hlt
    simp only [hlt.ne, ↓reduceIte]
    refine key _ 0 0 (tendsto_cos_div_exp_of_abs_lt (r := k + 2) (by push_cast; rfl)
      (abs_lt.2 ⟨by linarith, by linarith⟩)) (tendsto_cos_div_exp_of_abs_lt (r := k - 2)
      (by push_cast; rfl) (abs_lt.2 ⟨by linarith, by linarith⟩)) (by ring)

/-- The limit of one term of `sin_sum_ince_identity` at `z = iy`, divided by `exp((K + 2) y)`,
for `1 ≤ k ≤ K`. -/
theorem tendsto_sin_term {p k K : ℕ} (ξ η a : ℂ) (hk1 : 1 ≤ k) (hk : k ≤ K) :
    Tendsto (fun y : ℝ => a * ((η - (k : ℂ) ^ 2) * Complex.sin (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.sin (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.sin (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop
      (𝓝 (if k = K then a * (ξ / 2 * ((K : ℂ) - p) * (1 / 2 * I)) else 0)) := by
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h1 := tendsto_sin_div_exp_of_abs_lt (c := (k : ℂ)) (r := k) (N := K + 2) (by push_cast; rfl)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h3 := tendsto_sin_div_exp_of_abs_lt (c := (k : ℂ) - 2) (r := k - 2) (N := K + 2)
    (by push_cast; rfl) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have key : ∀ (L1 L2 : ℂ), Tendsto (fun y : ℝ => Complex.sin (((k : ℂ) + 2) * (I * y)) /
      (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop (𝓝 L2) → L1 = a * ((η - (k : ℂ) ^ 2) * 0 +
        ξ / 2 * ((k : ℂ) - p) * L2 - ξ / 2 * ((k : ℂ) + p) * 0) →
      Tendsto (fun y : ℝ => a * ((η - (k : ℂ) ^ 2) * Complex.sin (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.sin (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.sin (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ)) atTop (𝓝 L1) := by
    intro L1 L2 h2 hL
    rw [hL]
    refine ((((h1.const_mul _).add (h2.const_mul _)).sub (h3.const_mul _)).const_mul a).congr
      fun y => ?_
    ring
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp only [↓reduceIte]
    exact key _ (1 / 2 * I) (tendsto_sin_div_exp_self (by push_cast; rfl) (by linarith))
      (by ring)
  · have hlt' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hlt
    simp only [hlt.ne, ↓reduceIte]
    exact key _ 0 (tendsto_sin_div_exp_of_abs_lt (r := k + 2) (by push_cast; rfl)
      (abs_lt.2 ⟨by linarith, by linarith⟩)) (by ring)

/-- **Top coefficient** of a cosine Ince polynomial: if `f = ∑ A_k cos kz` (`k` over
`inceFrequencies p`) is a nontrivial solution of Ince's equation with `ξ ≠ 0`, then
`A_p ≠ 0`. -/
theorem coeff_top_ne_zero_of_cos_sum {p : ℕ} {ξ η : ℂ} (hξ : ξ ≠ 0) {A : ℕ → ℝ} {f : ℂ → ℂ}
    (hf : ∀ z, f z = ∑ k ∈ inceFrequencies p, (A k : ℂ) * Complex.cos (k * z))
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) : A p ≠ 0 := by
  intro hAp
  classical
  set S := (inceFrequencies p).filter (fun k => A k ≠ 0)
  have hfS : ∀ z, f z = ∑ k ∈ S, (A k : ℂ) * Complex.cos (k * z) := fun z => by
    rw [hf z, Finset.sum_filter_of_ne]
    intro k _ hk h0
    exact hk (by rw [h0, Complex.ofReal_zero, zero_mul])
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    obtain ⟨z, hz⟩ := hne
    exact hz (by rw [hfS z, hS, Finset.sum_empty])
  have hKS := S.max'_mem hSne
  obtain ⟨hKf, hAK⟩ := Finset.mem_filter.1 hKS
  set K := S.max' hSne
  rw [mem_inceFrequencies] at hKf
  have hKp : (K : ℂ) ≠ p := by exact_mod_cast fun h : K = p => hAK (h ▸ hAp)
  have hA : (A K : ℂ) ≠ 0 := by exact_mod_cast hAK
  have hlim := tendsto_finsetSum S fun k hk =>
    tendsto_cos_term (p := p) (K := K) ξ η (A k) (S.le_max' k hk)
  have h0 : ∀ y : ℝ, ∑ k ∈ S, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.cos (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.cos (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.cos (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ) = 0 := fun y => by
    rw [← Finset.sum_div, cos_sum_ince_identity hfS hs, zero_div]
  simp only [h0, Finset.sum_ite_eq', hKS, ↓reduceIte] at hlim
  have hv := tendsto_const_nhds_iff.1 hlim
  split_ifs at hv with hK0
  · rw [hK0, Nat.cast_zero] at hv hKp
    rw [hK0] at hA
    have : (A 0 : ℂ) * ξ * p = 0 := by linear_combination 2 * hv
    exact mul_ne_zero (mul_ne_zero hA hξ) (by simpa [eq_comm] using hKp) this
  · have : (A K : ℂ) * ξ * ((K : ℂ) - p) = 0 := by linear_combination (-4) * hv
    exact mul_ne_zero (mul_ne_zero hA hξ) (sub_ne_zero.2 hKp) this

/-- **Top coefficient** of a sine Ince polynomial: if `f = ∑ B_k sin kz` (`k` over
`inceFrequencies p`) is a nontrivial solution of Ince's equation with `ξ ≠ 0`, then
`B_p ≠ 0`. -/
theorem coeff_top_ne_zero_of_sin_sum {p : ℕ} {ξ η : ℂ} (hξ : ξ ≠ 0) {A : ℕ → ℝ} {f : ℂ → ℂ}
    (hf : ∀ z, f z = ∑ k ∈ inceFrequencies p, (A k : ℂ) * Complex.sin (k * z))
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) : A p ≠ 0 := by
  intro hAp
  classical
  set S := (inceFrequencies p).filter (fun k => A k ≠ 0 ∧ k ≠ 0)
  have hfS : ∀ z, f z = ∑ k ∈ S, (A k : ℂ) * Complex.sin (k * z) := fun z => by
    rw [hf z, Finset.sum_filter_of_ne]
    intro k _ hk
    refine ⟨fun h0 => hk (by rw [h0, Complex.ofReal_zero, zero_mul]), fun h0 => hk ?_⟩
    rw [h0, Nat.cast_zero, zero_mul, Complex.sin_zero, mul_zero]
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    obtain ⟨z, hz⟩ := hne
    exact hz (by rw [hfS z, hS, Finset.sum_empty])
  have hKS := S.max'_mem hSne
  obtain ⟨hKf, hAK, hK0⟩ := Finset.mem_filter.1 hKS
  set K := S.max' hSne
  rw [mem_inceFrequencies] at hKf
  have hKp : (K : ℂ) ≠ p := by exact_mod_cast fun h : K = p => hAK (h ▸ hAp)
  have hA : (A K : ℂ) ≠ 0 := by exact_mod_cast hAK
  have hlim := tendsto_finsetSum S fun k hk =>
    tendsto_sin_term (p := p) (K := K) ξ η (A k)
      (Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hk).2.2) (S.le_max' k hk)
  have h0 : ∀ y : ℝ, ∑ k ∈ S, (A k : ℂ) * ((η - (k : ℂ) ^ 2) * Complex.sin (k * (I * y)) +
      ξ / 2 * ((k : ℂ) - p) * Complex.sin (((k : ℂ) + 2) * (I * y)) -
      ξ / 2 * ((k : ℂ) + p) * Complex.sin (((k : ℂ) - 2) * (I * y))) /
        (Real.exp (((K : ℝ) + 2) * y) : ℂ) = 0 := fun y => by
    rw [← Finset.sum_div, sin_sum_ince_identity hfS hs, zero_div]
  simp only [h0, Finset.sum_ite_eq', hKS, ↓reduceIte] at hlim
  have hv := tendsto_const_nhds_iff.1 hlim
  have : (A K : ℂ) * ξ * ((K : ℂ) - p) * I = 0 := by linear_combination (-4) * hv
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA hξ) (sub_ne_zero.2 hKp)) I_ne_zero this

/-! ### Asymptotics along the imaginary axis -/

/-- `cos(iy)^p / exp(p y) → 2^{-p}` as `y → ∞`. -/
theorem tendsto_cos_I_pow_div_exp (p : ℕ) :
    Tendsto (fun y : ℝ => Complex.cos (I * y) ^ p / (Real.exp ((p : ℝ) * y) : ℂ)) atTop
      (𝓝 ((1 / 2) ^ p)) := by
  have h := (tendsto_cos_div_exp_self (c := 1) (N := 1) (Or.inl (by push_cast; rfl))
    one_pos).pow p
  refine h.congr fun y => ?_
  rw [Real.exp_nat_mul, one_mul, one_mul, div_pow]
  push_cast
  rfl

/-- **Leading behaviour of a cosine sum** along the imaginary axis: if `A_p ≠ 0`, then
`g(iy) / cos(iy)^p` tends to the same nonzero limit as `y → ±∞`. -/
theorem cos_sum_asymptotic {p : ℕ} {A : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : ∀ z, g z = ∑ k ∈ inceFrequencies p, (A k : ℂ) * Complex.cos (k * z)) (hA : A p ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atTop (𝓝 C) ∧
      Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atBot (𝓝 C) := by
  have hA' : (A p : ℂ) ≠ 0 := by exact_mod_cast hA
  have hev : ∀ y : ℝ, g (I * ↑(-y)) / Complex.cos (I * ↑(-y)) ^ p =
      g (I * y) / Complex.cos (I * y) ^ p := fun y => by
    simp only [hg, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  suffices h : ∃ C : ℂ, C ≠ 0 ∧
      Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atTop (𝓝 C) by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, h, (h.comp tendsto_neg_atBot_atTop).congr fun y => hev y⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨A 0, hA', tendsto_const_nhds.congr fun y => ?_⟩
    rw [hg, show inceFrequencies 0 = {0} by decide]
    simp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnum : Tendsto (fun y : ℝ => g (I * y) / (Real.exp ((p : ℝ) * y) : ℂ)) atTop
      (𝓝 (A p * (1 / 2))) := by
    have h := tendsto_finsetSum (inceFrequencies p) fun k hk =>
      (show Tendsto (fun y : ℝ => (A k : ℂ) * (Complex.cos (k * (I * y)) /
          (Real.exp ((p : ℝ) * y) : ℂ))) atTop (𝓝 (if k = p then (A k : ℂ) * (1 / 2) else 0))
        from by
          have hk' := (mem_inceFrequencies.1 hk).1
          rcases eq_or_lt_of_le hk' with rfl | hlt
          · simpa using (tendsto_cos_div_exp_self (Or.inl (by push_cast; rfl)) hpR).const_mul _
          · have hltR : (k : ℝ) < p := by exact_mod_cast hlt
            simp only [hlt.ne, ↓reduceIte]
            simpa using (tendsto_cos_div_exp_of_abs_lt (r := k) (N := p) (by push_cast; rfl)
              (by rw [abs_of_nonneg k.cast_nonneg]; exact hltR)).const_mul (A k : ℂ))
    simp only [Finset.sum_ite_eq', mem_inceFrequencies.2 ⟨le_rfl, rfl⟩, ↓reduceIte] at h
    refine h.congr fun y => ?_
    rw [hg, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨A p * (1 / 2) / (1 / 2) ^ p, by simp [hA'],
    (hnum.div (tendsto_cos_I_pow_div_exp p) (by simp)).congr fun y => ?_⟩
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by exact_mod_cast (Real.exp_pos _).ne')]

/-- **Leading behaviour of a sine sum** along the imaginary axis: if `1 ≤ p` and `B_p ≠ 0`,
then `g(iy) / cos(iy)^p` tends to `C ≠ 0` as `y → ∞` and to `-C` as `y → -∞`. -/
theorem sin_sum_asymptotic {p : ℕ} (hp : 1 ≤ p) {A : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : ∀ z, g z = ∑ k ∈ inceFrequencies p, (A k : ℂ) * Complex.sin (k * z)) (hA : A p ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atTop (𝓝 C) ∧
      Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atBot (𝓝 (-C)) := by
  have hA' : (A p : ℂ) ≠ 0 := by exact_mod_cast hA
  have hodd : ∀ y : ℝ, -(g (I * ↑(-y)) / Complex.cos (I * ↑(-y)) ^ p) =
      g (I * y) / Complex.cos (I * y) ^ p := fun y => by
    simp only [hg, Complex.ofReal_neg, mul_neg, Complex.cos_neg, Complex.sin_neg,
      Finset.sum_neg_distrib, neg_div, neg_neg]
  suffices h : ∃ C : ℂ, C ≠ 0 ∧
      Tendsto (fun y : ℝ => g (I * y) / Complex.cos (I * y) ^ p) atTop (𝓝 C) by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, h, (h.comp tendsto_neg_atBot_atTop).neg.congr fun y => hodd y⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnum : Tendsto (fun y : ℝ => g (I * y) / (Real.exp ((p : ℝ) * y) : ℂ)) atTop
      (𝓝 (A p * (1 / 2 * I))) := by
    have h := tendsto_finsetSum (inceFrequencies p) fun k hk =>
      (show Tendsto (fun y : ℝ => (A k : ℂ) * (Complex.sin (k * (I * y)) /
          (Real.exp ((p : ℝ) * y) : ℂ))) atTop
          (𝓝 (if k = p then (A k : ℂ) * (1 / 2 * I) else 0))
        from by
          have hk' := (mem_inceFrequencies.1 hk).1
          rcases eq_or_lt_of_le hk' with rfl | hlt
          · simpa using (tendsto_sin_div_exp_self (by push_cast; rfl) hpR).const_mul _
          · have hltR : (k : ℝ) < p := by exact_mod_cast hlt
            simp only [hlt.ne, ↓reduceIte]
            simpa using (tendsto_sin_div_exp_of_abs_lt (r := k) (N := p) (by push_cast; rfl)
              (by rw [abs_of_nonneg k.cast_nonneg]; exact hltR)).const_mul (A k : ℂ))
    simp only [Finset.sum_ite_eq', mem_inceFrequencies.2 ⟨le_rfl, rfl⟩, ↓reduceIte] at h
    refine h.congr fun y => ?_
    rw [hg, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨A p * (1 / 2 * I) / (1 / 2) ^ p, by simp [hA', I_ne_zero],
    (hnum.div (tendsto_cos_I_pow_div_exp p) (by simp)).congr fun y => ?_⟩
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by exact_mod_cast (Real.exp_pos _).ne')]

/-- **Asymptotic behaviour of `hc`, `hs`, `ξ > 0`** (DLMF §28.31(iii), Asymptotic Behavior,
first paragraph, first sentence): as `z = iy`, `y → ±∞`, `hc_p^m(z, ξ)` and `hs_p^m(z, ξ)`
behave as nonzero multiples of `exp(-¼ξ cos 2z) (cos z)^p`. This is the first conjunct of
`paraboloidal_asymptotic_pos`. -/
theorem paraboloidal_asymptotic_pos_hc_hs {ξ : ℝ} (hξ : 0 < ξ) {p m : ℕ} (hm : m ≤ p)
    (hpm : m % 2 = p % 2) :
    ∀ F : ℂ → ℂ, (F = fun z => paraboloidalHc p m z ξ) ∨
        (1 ≤ m ∧ F = fun z => paraboloidalHs p m z ξ) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => F (I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
          atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => F (I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
          atBot (𝓝 C₂) := by
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  rintro F (rfl | ⟨hm1, rfl⟩)
  · have hspec := inceC_characterization hm hpm ξ
    obtain ⟨A, hA⟩ := hspec.isPoly
    have hpos := hspec.pos
    have hne : ∃ z, inceC p m z ξ ≠ 0 := ⟨0, fun h => by simp [h] at hpos⟩
    obtain ⟨C, hC, h1, h2⟩ := cos_sum_asymptotic hA
      (coeff_top_ne_zero_of_cos_sum hξ' hA hspec.isInceSolution hne)
    refine ⟨C, C, hC, hC, h1.congr fun y => ?_, h2.congr fun y => ?_⟩ <;>
      (simp only [paraboloidalHc_def]; rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)])
  · have hspec := inceS_characterization hm1 hm hpm ξ
    obtain ⟨A, hA⟩ := hspec.isPoly
    have hpos := hspec.pos
    have hne : ∃ z, inceS p m z ξ ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      rw [show (fun z => inceS p m z ξ) = fun _ => 0 from funext h, deriv_const] at hpos
      simp at hpos
    obtain ⟨C, hC, h1, h2⟩ := sin_sum_asymptotic (hm1.trans hm) hA
      (coeff_top_ne_zero_of_sin_sum hξ' hA hspec.isInceSolution hne)
    refine ⟨C, -C, hC, neg_ne_zero.2 hC, h1.congr fun y => ?_, h2.congr fun y => ?_⟩ <;>
      (simp only [paraboloidalHs_def]; rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)])

end DLMF.Mathieu
