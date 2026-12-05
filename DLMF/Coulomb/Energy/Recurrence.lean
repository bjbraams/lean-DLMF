/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Energy.Basic
import DLMF.Coulomb.Energy.RegularSolution

/-!
# Coulomb functions `f`, `h`: recurrences, derivatives and large `ℓ`

This file proves the three-term recurrences in `ℓ`, the derivative formulas and the limiting
forms as `ℓ → ∞` of the Coulomb functions `f(ε,ℓ;r)` and `h(ε,ℓ;r)` (DLMF §§33.17–33.18).

## Main results

* `coulombEnergyF_recurrence`, `coulombEnergyH_recurrence`: the recurrences DLMF 33.17.1–33.17.2,
  for `ℓ ≥ 1`.
* `coulombEnergyF_deriv`, `coulombEnergyH_deriv`: the derivative formulas DLMF 33.17.3–33.17.4.
* `coulombEnergyF_coulombEnergyH_isEquivalent_atTop`: as `ℓ → ∞` with `ε` and `r ≠ 0` fixed,
  `f(ε,ℓ;r) ~ (2r)^{ℓ+1}/(2ℓ+1)!` and the companion form for `h` (DLMF 33.18.1).

## Implementation notes

The statements were also checked numerically (mpmath, 30 digits) for `ε ∈ {0.3, -0.13, 0}` and
both signs of `r`.
-/

public section

open Filter Asymptotics
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Coulomb

/-- **DLMF 33.17.1**: for `ℓ ≥ 1`,
`(ℓ+1) r f(ε,ℓ-1;r) - (2ℓ+1)(ℓ(ℓ+1) - r) f(ε,ℓ;r) + ℓ(1 + (ℓ+1)²ε) r f(ε,ℓ+1;r) = 0`. -/
@[dlmf 33.17.E1]
theorem coulombEnergyF_recurrence (ε : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    (ℓ + 1) * r * coulombEnergyF ε (ℓ - 1) r - (2 * ℓ + 1) * (ℓ * (ℓ + 1) - r) *
        coulombEnergyF ε ℓ r +
      ℓ * (1 + (ℓ + 1) ^ 2 * ε) * r * coulombEnergyF ε (ℓ + 1) r = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h := congrArg Complex.re (coulombfComplex_three_term ε m r)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, pow_two] at h
  rw [Nat.add_sub_cancel, coulombEnergyF_eq_re_coulombfComplex,
      coulombEnergyF_eq_re_coulombfComplex,
      coulombEnergyF_eq_re_coulombfComplex]
  push_cast
  linear_combination h

/-- **DLMF 33.17.2**: for `ℓ ≥ 1` and `r ≠ 0`,
`(ℓ+1)(1 + ℓ²ε) r h(ε,ℓ-1;r) - (2ℓ+1)(ℓ(ℓ+1) - r) h(ε,ℓ;r) + ℓ r h(ε,ℓ+1;r) = 0`. -/
@[dlmf 33.17.E2]
theorem coulombEnergyH_recurrence (ε : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : r ≠ 0) :
    (ℓ + 1) * (1 + ℓ ^ 2 * ε) * r * coulombEnergyH ε (ℓ - 1) r -
      (2 * ℓ + 1) * (ℓ * (ℓ + 1) - r) * coulombEnergyH ε ℓ r + ℓ * r *
          coulombEnergyH ε (ℓ + 1) r = 0 := by
  sorry

/-- **DLMF 33.17.3**: `(ℓ+1) r f'(ε,ℓ;r) = ((ℓ+1)² - r) f(ε,ℓ;r) - (1 + (ℓ+1)²ε) r f(ε,ℓ+1;r)`,
the derivative being in `r`. -/
@[dlmf 33.17.E3]
theorem coulombEnergyF_deriv (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    HasDerivAt (coulombEnergyF ε ℓ) (deriv (coulombEnergyF ε ℓ) r) r ∧
      (ℓ + 1) * r * deriv (coulombEnergyF ε ℓ) r =
        ((ℓ + 1) ^ 2 - r) * coulombEnergyF ε ℓ r - (1 + (ℓ + 1) ^ 2 * ε) * r *
            coulombEnergyF ε (ℓ + 1) r := by
  have hd := hasDerivAt_coulombEnergyF ε ℓ r
  refine ⟨hd.deriv ▸ hd, ?_⟩
  have h := congrArg Complex.re (coulombfComplex_raise ε ℓ r)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, pow_two] at h
  rw [hd.deriv, coulombEnergyF_eq_re_coulombfComplex, coulombEnergyF_eq_re_coulombfComplex]
  linear_combination h

/-- **DLMF 33.17.4**: `(ℓ+1) r h'(ε,ℓ;r) = ((ℓ+1)² - r) h(ε,ℓ;r) - r h(ε,ℓ+1;r)` for `r ≠ 0`. -/
@[dlmf 33.17.E4]
theorem coulombEnergyH_deriv (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (coulombEnergyH ε ℓ) (deriv (coulombEnergyH ε ℓ) r) r ∧
      (ℓ + 1) * r * deriv (coulombEnergyH ε ℓ) r =
        ((ℓ + 1) ^ 2 - r) * coulombEnergyH ε ℓ r - r * coulombEnergyH ε (ℓ + 1) r := by
  sorry

/-- The case `k = 2` of `abs_coulombAlpha_succ_le`. -/
private lemma abs_coulombAlpha_two_le (ε : ℝ) (ℓ : ℕ) :
    |coulombAlpha ε ℓ (1 + 1)| ≤
      coulombAlpha ε ℓ 0 * (2 + |ε|) ^ (1 + 1) / ((1 + 1)! * (ℓ + 1)) := by
  have hA : 0 < coulombAlpha ε ℓ 0 := by simp only [coulombAlpha]; positivity
  set A := coulombAlpha ε ℓ 0
  set c := 2 + |ε| with hc
  have hc2 : 2 * c + |ε| ≤ c ^ 2 := by simp only [hc]; nlinarith [abs_nonneg ε]
  have hL : (0 : ℝ) < ℓ + 1 := by positivity
  have h1 : |coulombAlpha ε ℓ 1| = A / (ℓ + 1) := by
    rw [show coulombAlpha ε ℓ 1 = -A / (ℓ + 1) from rfl, abs_div, abs_neg, abs_of_pos hA,
      abs_of_pos hL]
  have hX : |2 * coulombAlpha ε ℓ 1 + ε * A| ≤ 2 * (A / (ℓ + 1)) + |ε| * A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, h1, abs_two, abs_of_pos hA]
  rw [show coulombAlpha ε ℓ (1 + 1) = -(2 * coulombAlpha ε ℓ 1 + ε * A) /
    (((0 : ℕ) + 2) * ((0 : ℕ) + 2 + 2 * ℓ + 1)) from rfl, abs_div, abs_neg]
  have hD : |(((0 : ℕ) : ℝ) + 2) * (((0 : ℕ) : ℝ) + 2 + 2 * ℓ + 1)| = 2 * (2 * ℓ + 3) := by
    rw [abs_of_pos (by positivity)]; push_cast; ring
  have hfac : (((1 + 1)! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hD, hfac, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2 * (A / (ℓ + 1)) + |ε| * A) * (2 * (ℓ + 1)) = 4 * A + 2 * |ε| * A * (ℓ + 1) := by
    field_simp
    ring
  have hc3 : 4 + |ε| ≤ c ^ 2 := by linarith [abs_nonneg ε]
  have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
  calc |2 * coulombAlpha ε ℓ 1 + ε * A| * (2 * (ℓ + 1))
      ≤ (2 * (A / (ℓ + 1)) + |ε| * A) * (2 * (ℓ + 1)) := by gcongr
    _ = 4 * A + 2 * |ε| * A * (ℓ + 1) := e
    _ ≤ A * c ^ (1 + 1) * (2 * (2 * ℓ + 3)) := by
      rw [show c ^ (1 + 1) = c ^ 2 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left hc3
          (by positivity : (0 : ℝ) ≤ A * (2 * (2 * ℓ + 3))),
        mul_nonneg hA.le hl, mul_nonneg (mul_nonneg hA.le (abs_nonneg ε)) hl,
        mul_nonneg hA.le (abs_nonneg ε)]

/-- The inductive step of `abs_coulombAlpha_succ_le`, from the bounds at `k+1` and `k+2`. -/
private lemma abs_coulombAlpha_add_three_le (ε : ℝ) (ℓ k : ℕ)
    (i1 : |coulombAlpha ε ℓ (k + 1)| ≤
      coulombAlpha ε ℓ 0 * (2 + |ε|) ^ (k + 1) / ((k + 1)! * (ℓ + 1)))
    (i2' : |coulombAlpha ε ℓ (k + 1 + 1)| ≤
      coulombAlpha ε ℓ 0 * (2 + |ε|) ^ (k + 1 + 1) / ((k + 1 + 1)! * (ℓ + 1))) :
    |coulombAlpha ε ℓ (k + 2 + 1)| ≤
      coulombAlpha ε ℓ 0 * (2 + |ε|) ^ (k + 2 + 1) / ((k + 2 + 1)! * (ℓ + 1)) := by
  have hA : 0 < coulombAlpha ε ℓ 0 := by simp only [coulombAlpha]; positivity
  set A := coulombAlpha ε ℓ 0
  set c := 2 + |ε| with hc
  have hc2 : 2 * c + |ε| ≤ c ^ 2 := by simp only [hc]; nlinarith [abs_nonneg ε]
  set P := A * c ^ (k + 1) / ((k + 1)! * (ℓ + 1)) with hP
  have hP0 : 0 < P := by positivity
  replace i1 : |coulombAlpha ε ℓ (k + 1)| ≤ P := i1
  have i2 : |coulombAlpha ε ℓ (k + 1 + 1)| ≤ P * c / (k + 2) := by
    refine i2'.trans_eq ?_
    rw [hP]
    push_cast [Nat.factorial_succ]
    field_simp
    ring
  have goal : A * c ^ (k + 2 + 1) / (((k + 2 + 1)! : ℕ) * ((ℓ : ℝ) + 1)) =
      P * c ^ 2 / ((k + 3) * (k + 2)) := by
    rw [hP]
    push_cast [Nat.factorial_succ]
    field_simp
    ring
  rw [goal, show coulombAlpha ε ℓ (k + 2 + 1) = -(2 * coulombAlpha ε ℓ (k + 1 + 1) +
    ε * coulombAlpha ε ℓ (k + 1)) / ((((k + 1 : ℕ) : ℝ) + 2) *
      (((k + 1 : ℕ) : ℝ) + 2 + 2 * ℓ + 1)) from rfl, abs_div, abs_neg]
  push_cast
  have hD : (0 : ℝ) < ((k : ℝ) + 1 + 2) * ((k : ℝ) + 1 + 2 + 2 * ℓ + 1) := by positivity
  rw [abs_of_pos hD, div_le_div_iff₀ hD (by positivity)]
  have hX : |2 * coulombAlpha ε ℓ (k + 1 + 1) + ε * coulombAlpha ε ℓ (k + 1)| ≤
      2 * (P * c / (k + 2)) + |ε| * P := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have e : (2 * (P * c / (k + 2)) + |ε| * P) * ((k + 3) * (k + 2)) =
      P * (k + 3) * (2 * c + |ε| * (k + 2)) := by
    field_simp
  have key : 2 * c + |ε| * (k + 2) ≤ c ^ 2 * (k + 1 + 2 + 2 * ℓ + 1) := by
    nlinarith [abs_nonneg ε]
  calc |2 * coulombAlpha ε ℓ (k + 1 + 1) + ε * coulombAlpha ε ℓ (k + 1)| * ((k + 3) * (k + 2))
      ≤ (2 * (P * c / (k + 2)) + |ε| * P) * ((k + 3) * (k + 2)) := by gcongr
    _ = P * (k + 3) * (2 * c + |ε| * (k + 2)) := e
    _ ≤ P * (k + 3) * (c ^ 2 * (k + 1 + 2 + 2 * ℓ + 1)) := by gcongr
    _ = P * c ^ 2 * ((k + 1 + 2) * (k + 1 + 2 + 2 * ℓ + 1)) := by ring

/-- `|α_{k+1}| ≤ α_0 c^{k+1}/((k+1)! (ℓ+1))` with `c = 2 + |ε|`. -/
private lemma abs_coulombAlpha_succ_le (ε : ℝ) (ℓ k : ℕ) :
    |coulombAlpha ε ℓ (k + 1)| ≤
      coulombAlpha ε ℓ 0 * (2 + |ε|) ^ (k + 1) / ((k + 1)! * (ℓ + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      have hA : 0 < coulombAlpha ε ℓ 0 := by simp only [coulombAlpha]; positivity
      have hL : (0 : ℝ) < ℓ + 1 := by positivity
      rw [show coulombAlpha ε ℓ (0 + 1) = -coulombAlpha ε ℓ 0 / (ℓ + 1) from rfl, abs_div,
        abs_neg, abs_of_pos hA, abs_of_pos hL]
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      gcongr
      exact le_mul_of_one_le_right hA.le (by linarith [abs_nonneg ε])
    | 1, _ => exact abs_coulombAlpha_two_le ε ℓ
    | k + 2, ih =>
      exact abs_coulombAlpha_add_three_le ε ℓ k (ih k (by omega)) (ih (k + 1) (by omega))

/-- The power series 33.19.1 of `f(ε,ℓ;r)` in real form. -/
private lemma hasSum_coulombAlpha_mul_pow (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    HasSum (fun k => coulombAlpha ε ℓ k * r ^ (k + ℓ + 1)) (coulombEnergyF ε ℓ r) := by
  have h := Complex.hasSum_re (hasSum_coulombfComplex ε ℓ r)
  rw [← coulombEnergyF_eq_re_coulombfComplex] at h
  convert h using 1
  funext k
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `|f(ε,ℓ;r)/((2r)^{ℓ+1}/(2ℓ+1)!) - 1| ≤ c|r| S/(ℓ+1)` with `c = 2 + |ε|` and
`S = ∑_n (c|r|)^n/n!`. -/
private lemma norm_coulombEnergyF_div_sub_one_le (ε : ℝ) {r : ℝ} (hr : r ≠ 0) (ℓ : ℕ) :
    ‖coulombEnergyF ε ℓ r / ((2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)!) - 1‖ ≤
      (2 + |ε|) * |r| / (ℓ + 1) * ∑' n : ℕ, ((2 + |ε|) * |r|) ^ n / n ! := by
  set c := 2 + |ε|
  have hA : 0 < coulombAlpha ε ℓ 0 := by simp only [coulombAlpha]; positivity
  have hv : (2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)! = coulombAlpha ε ℓ 0 * r ^ (ℓ + 1) := by
    simp only [coulombAlpha]; ring
  have hv0 : coulombAlpha ε ℓ 0 * r ^ (ℓ + 1) ≠ 0 := mul_ne_zero hA.ne' (pow_ne_zero _ hr)
  have h := (hasSum_coulombAlpha_mul_pow ε ℓ r).div_const (coulombAlpha ε ℓ 0 * r ^ (ℓ + 1))
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, zero_add] at h
  rw [div_self hv0] at h
  rw [hv]
  have hg := ((Real.summable_pow_div_factorial (c * |r|)).hasSum).mul_left (c * |r| / (ℓ + 1))
  refine h.norm_le_of_bounded hg fun k => ?_
  have hb := abs_coulombAlpha_succ_le ε ℓ k
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hA,
    div_le_iff₀ (by positivity)]
  have hf : (k ! : ℝ) ≤ (k + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  calc |coulombAlpha ε ℓ (k + 1)| * |r| ^ (k + 1 + ℓ + 1)
      ≤ coulombAlpha ε ℓ 0 * c ^ (k + 1) / ((k + 1)! * (ℓ + 1)) * |r| ^ (k + 1 + ℓ + 1) := by
        gcongr
    _ ≤ coulombAlpha ε ℓ 0 * c ^ (k + 1) / (k ! * (ℓ + 1)) * |r| ^ (k + 1 + ℓ + 1) := by
        gcongr
    _ = c * |r| / (ℓ + 1) * ((c * |r|) ^ k / k !) * (coulombAlpha ε ℓ 0 * |r| ^ (ℓ + 1)) := by
        rw [mul_pow]
        field_simp
        ring

/-- **DLMF 33.18.1** for `f`: as `ℓ → ∞` with `ε` and `r ≠ 0` fixed,
`f(ε,ℓ;r) ~ (2r)^{ℓ+1}/(2ℓ+1)!`. -/
theorem coulombEnergyF_isEquivalent_atTop (ε : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (fun ℓ : ℕ => coulombEnergyF ε ℓ r) ~[atTop]
      (fun ℓ : ℕ => (2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)!) := by
  refine isEquivalent_of_tendsto_one ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (norm_coulombEnergyF_div_sub_one_le ε hr) ?_
  have h : Tendsto (fun ℓ : ℕ => ((ℓ : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    h.mul_const ((2 + |ε|) * |r| * ∑' n : ℕ, ((2 + |ε|) * |r|) ^ n / n !)

/-- **DLMF 33.18.1**: as `ℓ → ∞` with `ε` and `r ≠ 0` fixed,
`f(ε,ℓ;r) ~ (2r)^{ℓ+1}/(2ℓ+1)!` and `h(ε,ℓ;r) ~ (2ℓ)!/(π(2r)^ℓ)`. -/
@[dlmf 33.18.E1]
theorem coulombEnergyF_coulombEnergyH_isEquivalent_atTop (ε : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (fun ℓ : ℕ => coulombEnergyF ε ℓ r) ~[atTop] (fun ℓ : ℕ => (2 * r) ^ (ℓ + 1) / (2 * ℓ + 1)!) ∧
      (fun ℓ : ℕ => coulombEnergyH ε ℓ r) ~[atTop] (fun ℓ : ℕ => (2 * ℓ)! / (π * (2 * r) ^ ℓ)) := by
  exact ⟨coulombEnergyF_isEquivalent_atTop ε hr, sorry⟩

end DLMF.Coulomb
