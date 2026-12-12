/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
import DLMFMathlib.Analysis.Complex.PolynomialPath
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Elliptic umbilic Stokes set

DLMF 36.5(iii) describes the sheet symmetric in `y` by the normalized saddle parameters
in 36.5.11–36.5.14. A completed square gives a constant-real-phase connection between
the real saddle and the saddle with nonzero imaginary part.
-/

public noncomputable section

open Complex Set Polynomial
open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-- The auxiliary quantity of the elliptic umbilic Stokes set (DLMF 36.5.13), with
`η = y/z²`: `w = u - 2/3 + ((2/3 - u)² + |η/6| ((2/3 - u)/u)^{1/2})^{1/2}`. -/
@[expose,
  dlmf 36.5.E13]
def ellipticStokesW (u η : ℝ) : ℝ :=
  u - 2 / 3 + Real.sqrt ((2 / 3 - u) ^ 2 + |η / 6| * Real.sqrt ((2 / 3 - u) / u))

/-- Defining equation of `ellipticStokesW`. -/
theorem ellipticStokesW_def (u η : ℝ) :
    ellipticStokesW u η =
      u - 2 / 3 + Real.sqrt ((2 / 3 - u) ^ 2 + |η / 6| * Real.sqrt ((2 / 3 - u) / u)) :=
  rfl

/-- Real parameters encoding an elliptic umbilic Stokes saddle. -/
private lemma ellipticStokesSaddleData {u y : ℝ} (hu : 0 < u) (hu' : u < 1 / 6)
    (heq : 8 * u ^ 3 - 4 * u ^ 2 - |y / 3| * Real.sqrt (u / (2 / 3 - u)) =
      y ^ 2 / (6 * ellipticStokesW u y) - 2 * ellipticStokesW u y ^ 3 -
        2 * ellipticStokesW u y ^ 2) :
    ∃ (q w : ℝ), 0 < w ∧ u ^ 2 < q ∧
      q = |y| / 6 * Real.sqrt (u / (2 / 3 - u)) ∧ y ^ 2 * u = 36 * (2 / 3 - u) * q ^ 2 ∧
      w ^ 2 + 2 * (2 / 3 - u) * w = (2 / 3 - u) * q / u ∧
      8 * u ^ 3 - 4 * u ^ 2 - 2 * q = y ^ 2 / (6 * w) - 2 * w ^ 3 - 2 * w ^ 2 := by
  let b := 2 / 3 - u
  have hb : 0 < b := by dsimp [b]; linarith
  let q := |y| / 6 * Real.sqrt (u / b)
  let w := ellipticStokesW u y
  have hy : y ≠ 0 := by
    intro hy
    have hw : ellipticStokesW u y = 0 := by
      rw [ellipticStokesW_def, hy]
      norm_num [Real.sqrt_sq (show 0 ≤ 2 / 3 - u from hb.le)]
    rw [hw, hy] at heq
    norm_num at heq
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hu) (show 2 * u - 1 < 0 by linarith)]
  have hq : 0 < q := by dsimp [q]; exact mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hs₁ : Real.sqrt (u / b) ^ 2 = u / b := Real.sq_sqrt (by positivity)
  have hs₂ : Real.sqrt (b / u) ^ 2 = b / u := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (u / b) * (b / u) = Real.sqrt (b / u) := by
    have hh : (Real.sqrt (u / b) * (b / u)) ^ 2 = Real.sqrt (b / u) ^ 2 := by
      rw [mul_pow, hs₁, hs₂]
      field_simp
    have he := (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg (b / u))] at he
  have hrad : |y / 6| * Real.sqrt (b / u) = b * q / u := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), ← hs]
    dsimp [q]
    ring
  have hw_def : w = -b + Real.sqrt (b ^ 2 + b * q / u) := by
    rw [show w = ellipticStokesW u y from rfl, ellipticStokesW_def, ← hrad]
    dsimp [b]
    ring_nf
  have hw : 0 < w := by
    rw [hw_def]
    have hp : 0 < b * q / u := by positivity
    have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 + b * q / u by positivity)
    by_contra! h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (b ^ 2 + b * q / u))
      (show Real.sqrt (b ^ 2 + b * q / u) ≤ b by linarith) 2
    linarith
  have hwrel : w ^ 2 + 2 * b * w = b * q / u := by
    rw [hw_def]
    linear_combination Real.sq_sqrt (show 0 ≤ b ^ 2 + b * q / u by positivity)
  have hysq : y ^ 2 * u = 36 * b * q ^ 2 := by
    dsimp [q]
    rw [mul_pow, hs₁, div_pow, sq_abs]
    field_simp
    ring
  have he : 8 * u ^ 3 - 4 * u ^ 2 - 2 * q = y ^ 2 / (6 * w) - 2 * w ^ 3 - 2 * w ^ 2 := by
    have he' : |y / 3| * Real.sqrt (u / b) = 2 * q := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp [q]
      ring
    rw [← he']
    exact heq
  have hqu : u ^ 2 < q := by
    by_contra! hbad
    have hwrel' := hwrel
    field_simp [hu.ne'] at hwrel'
    have hwle : w ≤ u / 2 := by
      have hh := mul_le_mul_of_nonneg_left hbad hb.le
      by_contra! h
      have hbmul := mul_pos hb (sub_pos.mpr (show u < 2 * w by linarith))
      have hn := mul_nonneg hu.le (sq_nonneg w)
      nlinarith [mul_pos hu hbmul]
    have hqw : 2 * u * w ≤ q := by
      have hh := mul_nonneg hu.le (sq_nonneg w)
      by_contra! h
      have hbmul := mul_pos hb (sub_pos.mpr h)
      nlinarith
    have hquot : y ^ 2 / (6 * w) = 6 * q * (w + 2 * b) := by
      field_simp [hw.ne']
      apply (mul_left_injective₀ hu.ne')
      linear_combination hysq - 36 * q * hwrel'
    have hb' : 1 / 2 < b := by dsimp [b]; linarith
    have hlow : 12 * u * w ≤ 6 * q * (w + 2 * b) := by
      calc
        _ ≤ 6 * q := by linarith [hqw]
        _ = 6 * q * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    have hw₁ : w ≤ 1 := by linarith
    have hww := mul_le_mul_of_nonneg_left hw₁ (sq_nonneg w)
    have hwu := mul_le_mul_of_nonneg_right (show 2 * w ≤ u by linarith) hw.le
    have hright : 0 < 6 * q * (w + 2 * b) - 2 * w ^ 3 - 2 * w ^ 2 := by
      nlinarith [mul_pos hu hw]
    have hleft : 8 * u ^ 3 - 4 * u ^ 2 - 2 * q < 0 := by
      nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hu) (show 2 * u - 1 < 0 by linarith)]
    rw [hquot] at he
    linarith
  exact ⟨q, w, hw, hqu, rfl, hysq, hwrel, he⟩

/-- The first coordinate derivative of the elliptic umbilic phase. -/
private lemma ellipticUmbilicPotential_deriv_fst (s t : ℂ) (x y z : ℝ) :
    deriv (fun v => ellipticUmbilicPotential v t x y z) s =
      3 * s ^ 2 - 3 * t ^ 2 + 2 * (z : ℂ) * s + x := by
  have hD := (((((hasDerivAt_id s).pow 3).sub ((hasDerivAt_id s).mul_const (3 * t ^ 2))).add
    ((((hasDerivAt_id s).pow 2).add_const (t ^ 2)).const_mul (z : ℂ))).add_const ((y : ℂ) * t)).add
      ((hasDerivAt_id s).const_mul (x : ℂ))
  have he : (fun v => ellipticUmbilicPotential v t x y z) =
      fun v : ℂ => v ^ 3 - v * (3 * t ^ 2) + z * (v ^ 2 + t ^ 2) + y * t + x * v := by
    funext v
    simp only [ellipticUmbilicPotential_def]
    ring
  rw [he]
  have hh := hD.deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq] at hh
  convert hh using 1
  norm_num
  ring

/-- Derivative of the elliptic umbilic potential in the second coordinate. -/
private lemma ellipticUmbilicPotential_deriv_snd (s t : ℂ) (x y z : ℝ) :
    deriv (fun v => ellipticUmbilicPotential s v x y z) t = (2 * (z : ℂ) - 6 * s) * t + y := by
  have hD := (((((hasDerivAt_id t).pow 2).const_mul ((z : ℂ) - 3 * s)).add
    ((hasDerivAt_id t).const_mul (y : ℂ))).add_const (s ^ 3 + z * s ^ 2 + (x : ℂ) * s))
  have he : (fun v => ellipticUmbilicPotential s v x y z) =
      fun v : ℂ => (z - 3 * s) * v ^ 2 + y * v + (s ^ 3 + z * s ^ 2 + (x : ℂ) * s) := by
    funext v
    simp only [ellipticUmbilicPotential_def]
    ring
  rw [he]
  have hh := hD.deriv
  simp only [Pi.add_apply, Pi.pow_apply, id_eq] at hh
  rw [hh]
  norm_num
  ring

/-- Completing the square about the second coordinate of a saddle of the normalized phase. -/
private lemma ellipticUmbilicPotential_complete_square (x y : ℝ) {p : ℂ} (hp : p ≠ 0) (t : ℂ) :
    ellipticUmbilicPotential (p + 1 / 3) t x y 1 =
      p ^ 3 + 2 * p ^ 2 + (1 + (x : ℂ)) * p + (4 / 27 + (x : ℂ) / 3) +
        (y : ℂ) ^ 2 / (12 * p) - 3 * p * (t - (y : ℂ) / (6 * p)) ^ 2 := by
  rw [ellipticUmbilicPotential_def, Complex.ofReal_one, one_mul]
  field_simp
  ring

/-- A quartic root yields a critical point of the elliptic umbilic potential. -/
private lemma ellipticUmbilicPotential_criticalPoint_of_quartic {x y : ℝ} {p : ℂ} (hp : p ≠ 0)
    (h : p ^ 4 + 4 / 3 * p ^ 3 + (1 + (x : ℂ)) / 3 * p ^ 2 - (y : ℂ) ^ 2 / 36 = 0) :
    IsCriticalPoint₂ (fun s t => ellipticUmbilicPotential s t x y 1)
      (p + 1 / 3) ((y : ℂ) / (6 * p)) ∧
      ellipticUmbilicPotential (p + 1 / 3) ((y : ℂ) / (6 * p)) x y 1 =
        (y : ℂ) ^ 2 / (6 * p) - 2 * p ^ 3 - 2 * p ^ 2 + (4 / 27 + (x : ℂ) / 3) := by
  have hcoef : 1 + (x : ℂ) = (y : ℂ) ^ 2 / (12 * p ^ 2) - 3 * p ^ 2 - 4 * p := by
    field_simp
    linear_combination 36 * h
  refine ⟨?_, ?_⟩
  · rw [isCriticalPoint₂_iff, ellipticUmbilicPotential_deriv_fst,
      ellipticUmbilicPotential_deriv_snd]
    simp only [Complex.ofReal_one]
    constructor
    · field_simp
      linear_combination 324 * h
    · field_simp
      ring
  · rw [ellipticUmbilicPotential_complete_square x y hp, sub_self]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, hcoef]
    field_simp
    ring

/-- Factorization of the quartic at the Stokes saddle parameters. -/
private lemma ellipticUmbilicQuartic_factor {x y u q : ℝ} (hu : 0 < u)
    (hY : y ^ 2 * u = 36 * (2 / 3 - u) * q ^ 2)
    (hX : x = -1 + 8 * u - 12 * u ^ 2 + 3 * q * (1 - (2 / 3 - u) / u)) (p : ℂ) :
    p ^ 4 + 4 / 3 * p ^ 3 + (1 + (x : ℂ)) / 3 * p ^ 2 - (y : ℂ) ^ 2 / 36 =
      (p ^ 2 + 2 * (u : ℂ) * p + q) *
        (p ^ 2 + 2 * (2 / 3 - (u : ℂ)) * p - (2 / 3 - (u : ℂ)) * q / u) := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hYc := congrArg Complex.ofReal hY
  push_cast at hYc
  rw [hX]
  push_cast
  field_simp
  linear_combination -3 * hYc

/-- A line of shifted first coordinates lifts to a path of constant real phase. -/
private lemma ellipticUmbilicPotential_exists_phase_path {x y w : ℝ} (hw : 0 < w)
    {p : ℂ} (hp : p.im ≠ 0)
    (hlevel : (ellipticUmbilicPotential ((w : ℂ) + 1 / 3) ((y : ℂ) / (6 * w)) x y 1).re =
      (ellipticUmbilicPotential (p + 1 / 3) ((y : ℂ) / (6 * p)) x y 1).re) :
    ∃ γ : ℝ → ℂ × ℂ, ContinuousOn γ (Icc 0 1) ∧
      γ 0 = ((w : ℂ) + 1 / 3, (y : ℂ) / (6 * w)) ∧
      γ 1 = (p + 1 / 3, (y : ℂ) / (6 * p)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (ellipticUmbilicPotential (γ s).1 (γ s).2 x y 1).re =
        (ellipticUmbilicPotential ((w : ℂ) + 1 / 3) ((y : ℂ) / (6 * w)) x y 1).re := by
  let P : ℂ[X] := X ^ 3 + C 2 * X ^ 2 + C (1 + (x : ℂ)) * X + C (4 / 27 + (x : ℂ) / 3)
  have hP (q t : ℂ) : ellipticUmbilicPotential (q + 1 / 3) t x y 1 =
      P.eval q + (-3) * q * t ^ 2 + (y : ℂ) * t := by
    simp [P, ellipticUmbilicPotential_def]
    ring
  have hcrit (q : ℂ) (hq : q ≠ 0) :
      ellipticUmbilicPotential (q + 1 / 3) ((y : ℂ) / (6 * q)) x y 1 =
        P.eval q - (y : ℂ) ^ 2 / (4 * (-3) * q) := by
    rw [hP]
    field_simp
    ring
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (w : ℂ) + (p - w) * (t : ℂ) ≠ 0 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simpa [← h] using Complex.ofReal_ne_zero.mpr hw.ne'
    · intro he
      have hh := congrArg Complex.im he
      simp [Complex.add_im, Complex.sub_im, Complex.mul_im, hp, h.ne'] at hh
  rw [hcrit _ (Complex.ofReal_ne_zero.mpr hw.ne'), hcrit _ (fun h => hp (by simp [h]))] at hlevel
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγp⟩ := Complex.exists_phasePath_of_polynomial_quadratic
    P (k := -3) (e := (y : ℂ)) (by norm_num) havoid hlevel
  let Γ (t : ℝ) := ((γ t).1 + 1 / 3, (γ t).2)
  refine ⟨Γ, (hγ.fst.add continuousOn_const).prodMk hγ.snd, ?_, ?_, ?_⟩
  · simp [Γ, hγ₀]
    ring_nf
  · simp [Γ, hγ₁]
    ring_nf
  · intro t ht
    dsimp only [Γ]
    rw [hP, hcrit _ (Complex.ofReal_ne_zero.mpr hw.ne')]
    exact hγp t ht

/-- The two saddles of the symmetric sheet in normalized coordinates. -/
private lemma mem_umbilicStokesSet_elliptic_normalized {x y u : ℝ} (hu : 0 < u) (hu' : u < 1 / 6)
    (hx : x = -1 - 12 * u ^ 2 + 8 * u -
      |y| * (1 / 3 - u) / Real.sqrt (u * (2 / 3 - u)))
    (heq : 8 * u ^ 3 - 4 * u ^ 2 - |y / 3| * Real.sqrt (u / (2 / 3 - u)) =
      y ^ 2 / (6 * ellipticStokesW u y) - 2 * ellipticStokesW u y ^ 3 -
        2 * ellipticStokesW u y ^ 2) :
    (x, y, 1) ∈ umbilicStokesSet ellipticUmbilicPotential := by
  obtain ⟨q, w, hw, hqu, hq, hy, hwrel, hphase⟩ := ellipticStokesSaddleData hu hu' heq
  have hqpos : 0 < q := (sq_pos_of_pos hu).trans hqu
  let b := 2 / 3 - u
  have hb : 0 < b := by dsimp [b]; linarith
  have hx' : x = -1 + 8 * u - 12 * u ^ 2 + 3 * q * (1 - (2 / 3 - u) / u) := by
    have hs : Real.sqrt (u / b) * Real.sqrt (u * b) = u := by
      rw [← Real.sqrt_mul (by positivity), show u / b * (u * b) = u ^ 2 by field_simp,
        Real.sqrt_sq hu.le]
    have hp : 6 * q * Real.sqrt (u * b) = |y| * u := by
      calc
        _ = |y| * (Real.sqrt (u / b) * Real.sqrt (u * b)) := by rw [hq]; dsimp [b]; ring
        _ = _ := by rw [hs]
    have he : |y| * (1 / 3 - u) / Real.sqrt (u * b) = 6 * q * (1 / 3 - u) / u := by
      have hne := (Real.sqrt_pos.mpr (mul_pos hu hb)).ne'
      field_simp
      linear_combination -3 * (1 / 3 - u) * hp
    rw [hx, show 2 / 3 - u = b from rfl, he]
    field_simp
    dsimp [b]
    ring
  let v := Real.sqrt (q - u ^ 2)
  have hv : 0 < v := Real.sqrt_pos.2 (sub_pos.mpr hqu)
  have hvsq : v ^ 2 = q - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hqu.le)
  let p : ℂ := -(u : ℂ) + I * (v : ℂ)
  have hp_re : p.re = -u := by simp [p, Complex.add_re, Complex.mul_re]
  have hp_im : p.im = v := by simp [p, Complex.add_im, Complex.mul_im]
  have hp_im_ne : p.im ≠ 0 := hp_im.trans_ne hv.ne'
  have hp : p ≠ 0 := fun h => hp_im_ne (by simp [h])
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hpquad : p ^ 2 + 2 * (u : ℂ) * p + q = 0 := by
    have hh := congrArg Complex.ofReal hvsq
    push_cast at hh
    dsimp only [p]
    linear_combination -hh + (v : ℂ) ^ 2 * Complex.I_sq
  have hwquad : (w : ℂ) ^ 2 + 2 * (2 / 3 - (u : ℂ)) * w - (2 / 3 - (u : ℂ)) * q / u = 0 := by
    have hh := congrArg Complex.ofReal hwrel
    push_cast at hh
    exact sub_eq_zero.mpr hh
  have hwpol := (ellipticUmbilicQuartic_factor hu hy hx' (w : ℂ)).trans (by rw [hwquad, mul_zero])
  have hppol := (ellipticUmbilicQuartic_factor hu hy hx' p).trans (by rw [hpquad, zero_mul])
  obtain ⟨hwcrit, hwphase⟩ := ellipticUmbilicPotential_criticalPoint_of_quartic hwc hwpol
  obtain ⟨hpcrit, hpphase⟩ := ellipticUmbilicPotential_criticalPoint_of_quartic hp hppol
  have hns : Complex.normSq p = q := by
    rw [Complex.normSq_apply, hp_re, hp_im]
    nlinarith only [hvsq]
  have hquot : ((y : ℂ) ^ 2 / (6 * p)).re = -(6 * (2 / 3 - u) * q) := by
    have he : (y : ℂ) ^ 2 / (6 * p) = (↑(y ^ (2 : ℕ) / 6 : ℝ) : ℂ) * p⁻¹ := by
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [he]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re, hp_re, hns]
    field_simp [hqpos.ne']
    linear_combination -3 * hy
  have hwre : ((y : ℂ) ^ 2 / (6 * w) - 2 * (w : ℂ) ^ 3 - 2 * (w : ℂ) ^ 2 +
      (4 / 27 + (x : ℂ) / 3)).re =
      y ^ 2 / (6 * w) - 2 * w ^ 3 - 2 * w ^ 2 + (4 / 27 + x / 3) := by
    rw [show (4 / 27 : ℂ) = ((4 / 27 : ℝ) : ℂ) by norm_num]
    exact_mod_cast (Complex.ofReal_re
      (y ^ (2 : ℕ) / (6 * w) - 2 * w ^ (3 : ℕ) - 2 * w ^ (2 : ℕ) + (4 / 27 + x / 3)))
  have hpre : (ellipticUmbilicPotential (p + 1 / 3) ((y : ℂ) / (6 * p)) x y 1).re =
      8 * u ^ 3 - 4 * u ^ 2 - 2 * q + (4 / 27 + x / 3) := by
    rw [hpphase, Complex.add_re, Complex.sub_re, Complex.sub_re, hquot]
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, hp_re, hp_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_re, Complex.normSq_ofNat, zero_mul, mul_zero, one_mul, sub_zero]
    linear_combination (2 - 6 * u) * hvsq
  have hEq : (ellipticUmbilicPotential ((w : ℂ) + 1 / 3) ((y : ℂ) / (6 * w)) x y 1).re =
      (ellipticUmbilicPotential (p + 1 / 3) ((y : ℂ) / (6 * p)) x y 1).re := by
    rw [hwphase, hwre, hpre, hphase]
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγp⟩ := ellipticUmbilicPotential_exists_phase_path hw hp_im_ne hEq
  have him : (p + 1 / 3 : ℂ).im ≠ 0 := by simpa [Complex.add_im, Complex.div_im] using hp_im_ne
  have hne : ((w : ℂ) + 1 / 3, (y : ℂ) / (6 * w)) ≠ (p + 1 / 3, (y : ℂ) / (6 * p)) := by
    intro h
    apply him
    have hh := congrArg Prod.fst h
    change (w : ℂ) + 1 / 3 = p + 1 / 3 at hh
    rw [← hh]
    norm_num [Complex.add_im, Complex.div_im]
  refine ⟨w + 1 / 3, y / (6 * w), (p + 1 / 3, (y : ℂ) / (6 * p)), Or.inl him, ?_⟩
  push_cast
  exact ⟨hwcrit, hpcrit, hne, γ, hγ, hγ₀, hγ₁, hγp⟩

/-- Real dilations preserve elliptic umbilic saddle connections. -/
private lemma mem_umbilicStokesSet_elliptic_scale {x y ρ : ℝ} (hρ : ρ ≠ 0)
    (h : (x, y, 1) ∈ umbilicStokesSet ellipticUmbilicPotential) :
    (ρ ^ 2 * x, ρ ^ 2 * y, ρ) ∈ umbilicStokesSet ellipticUmbilicPotential := by
  obtain ⟨s, t, p, hpim, hst, hp, hne, γ, hγ, hγ₀, hγ₁, hlevel⟩ := h
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  let scale (v : ℂ × ℂ) := ((ρ : ℂ) * v.1, (ρ : ℂ) * v.2)
  have hphase (s t : ℂ) :
      ellipticUmbilicPotential ((ρ : ℂ) * s) ((ρ : ℂ) * t) (ρ ^ 2 * x) (ρ ^ 2 * y) ρ =
        (ρ : ℂ) ^ 3 * ellipticUmbilicPotential s t x y 1 := by
    simp only [ellipticUmbilicPotential_def, Complex.ofReal_one]
    push_cast
    ring
  have hcrit (s t : ℂ) (hp : IsCriticalPoint₂ (fun s t => ellipticUmbilicPotential s t x y 1) s t) :
      IsCriticalPoint₂ (fun s t => ellipticUmbilicPotential s t (ρ ^ 2 * x) (ρ ^ 2 * y) ρ)
        ((ρ : ℂ) * s) ((ρ : ℂ) * t) := by
    rw [isCriticalPoint₂_iff, ellipticUmbilicPotential_deriv_fst,
      ellipticUmbilicPotential_deriv_snd] at hp ⊢
    simp only [Complex.ofReal_one] at hp
    constructor <;> push_cast
    · linear_combination (ρ : ℂ) ^ 2 * hp.1
    · linear_combination (ρ : ℂ) ^ 2 * hp.2
  refine ⟨ρ * s, ρ * t, scale p, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [scale]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact hpim.imp (mul_ne_zero hρ) (mul_ne_zero hρ)
  · push_cast
    exact hcrit _ _ hst
  · exact hcrit _ _ hp
  · intro hn
    push_cast at hn
    apply hne
    exact Prod.ext (mul_left_cancel₀ hρ' (congrArg Prod.fst hn))
      (mul_left_cancel₀ hρ' (congrArg Prod.snd hn))
  · refine ⟨scale ∘ γ, (show Continuous scale by dsimp [scale]; fun_prop).comp_continuousOn hγ,
      ?_, ?_, ?_⟩
    · simp [scale, hγ₀, Complex.ofReal_mul]
    · simp [hγ₁]
    · intro a ha
      dsimp only [Function.comp_apply, scale]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hphase, hphase, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hlevel a ha]

/-- The elliptic umbilic Stokes set (DLMF 36.5.11–36.5.14): the sheet symmetric under `y ↦ -y`
is given, for `z ≠ 0`, by
`x/z² = -1 - 12u² + 8u - |y/z²|(1/3 - u)/(u(2/3 - u))^{1/2}` (36.5.11), where `0 < u < 1/6`
(36.5.14) is a root of
`8u³ - 4u² - |y/(3z²)|(u/(2/3 - u))^{1/2} = y²/(6wz⁴) - 2w³ - 2w²` (36.5.12) with `w` from
36.5.13 (`ellipticStokesW`). The other two sheets are its rotations by `±2π/3`
(36.2.26). -/
@[dlmf 36.5.E11, dlmf 36.5.E12, dlmf 36.5.E14, dlmf 36.5.iii]
theorem umbilicStokesSet_elliptic_param {y z u : ℝ} (hz : z ≠ 0) (hu : 0 < u)
    (hu' : u < 1 / 6)
    (heq : 8 * u ^ 3 - 4 * u ^ 2 - |y / (3 * z ^ 2)| * Real.sqrt (u / (2 / 3 - u)) =
      y ^ 2 / (6 * ellipticStokesW u (y / z ^ 2) * z ^ 4) -
        2 * ellipticStokesW u (y / z ^ 2) ^ 3 - 2 * ellipticStokesW u (y / z ^ 2) ^ 2) :
    (z ^ 2 * (-1 - 12 * u ^ 2 + 8 * u -
        |y / z ^ 2| * (1 / 3 - u) / Real.sqrt (u * (2 / 3 - u))), y, z) ∈
      umbilicStokesSet ellipticUmbilicPotential := by
  let Y := y / z ^ 2
  let X := -1 - 12 * u ^ 2 + 8 * u - |Y| * (1 / 3 - u) / Real.sqrt (u * (2 / 3 - u))
  have hy : z ^ 2 * Y = y := by dsimp [Y]; field_simp
  have hy₀ : y / (3 * z ^ 2) = Y / 3 := by dsimp [Y]; field_simp
  have hy₂ : y ^ 2 / (6 * ellipticStokesW u Y * z ^ 4) = Y ^ 2 / (6 * ellipticStokesW u Y) := by
    by_cases hw : ellipticStokesW u Y = 0
    · simp [hw]
    · rw [show Y ^ 2 = y ^ 2 / z ^ 4 from by dsimp [Y]; rw [div_pow, ← pow_mul]]
      field_simp
  change 8 * u ^ 3 - 4 * u ^ 2 - |y / (3 * z ^ 2)| * Real.sqrt (u / (2 / 3 - u)) =
      y ^ 2 / (6 * ellipticStokesW u Y * z ^ 4) -
        2 * ellipticStokesW u Y ^ 3 - 2 * ellipticStokesW u Y ^ 2 at heq
  rw [hy₀, hy₂] at heq
  have hh := mem_umbilicStokesSet_elliptic_scale hz
    (mem_umbilicStokesSet_elliptic_normalized hu hu' (x := X) rfl heq)
  rw [hy] at hh
  exact hh

end DLMF.CoalescingSaddles
