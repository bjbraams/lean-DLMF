/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.ComplexEnvelopes
public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Analysis.RCLike.Sqrt
import DLMFMathlib.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Progressive complex Airy Green kernels

A progressive square-root lift stays on the principal branch after rotating into
its initial recessive sector. Adjacent Airy weights are reciprocal on the sector
pair visited by such a path. The weighted determinant bounds and the scaled Airy
Wronskian give the two Green kernels used in the complex turning-point expansion.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11, §§8–9, pp. 413–418.
-/

public noncomputable section

open Complex Set Filter ODE DLMF.Airy.ComplexEnvelope
open scoped Real Topology

namespace DLMF.AsymptoticApproximations

namespace ComplexAiry

set_option maxHeartbeats 600000

/-- Every Airy rotation is nonzero. -/
theorem rotation_ne_zero (j : ℤ) : rotation j ≠ 0 := by
  intro h
  have he := norm_rotation j
  rw [h, norm_zero] at he
  exact zero_ne_one he

/-- The principal logarithm of the first Airy rotation is `-2πi/3`. -/
private theorem log_rotation_one :
    log (rotation 1) = -(2 * Real.pi * I / 3) := by
  rw [rotation_def, Int.cast_one, mul_one, show (-2 * (Real.pi : ℂ) * I / 3) =
    -(2 * Real.pi * I / 3) by ring]
  apply log_exp <;> norm_num [mul_im] <;> linarith [Real.pi_pos]

/-- The first Airy rotation has principal argument `-2π/3`. -/
private theorem arg_rotation_one : arg (rotation 1) = -(2 * Real.pi / 3) := by
  have H := congrArg Complex.im log_rotation_one
  norm_num [log_im, mul_im] at H ⊢
  linarith

/-- The principal logarithm of the inverse Airy rotation is `2πi/3`. -/
private theorem log_rotation_neg_one :
    log (rotation (-1)) = 2 * Real.pi * I / 3 := by
  rw [rotation_def, Int.cast_neg, Int.cast_one, mul_neg_one,
    show -(-2 * (Real.pi : ℂ) * I) / 3 = 2 * Real.pi * I / 3 by ring]
  apply log_exp <;> norm_num [mul_im] <;> linarith [Real.pi_pos]

/-- The inverse Airy rotation has principal argument `2π/3`. -/
private theorem arg_rotation_neg_one : arg (rotation (-1)) = 2 * Real.pi / 3 := by
  have H := congrArg Complex.im log_rotation_neg_one
  norm_num [log_im, mul_im] at H ⊢
  linarith

/-- The two neighboring Airy rotations are multiplicative inverses. -/
private theorem rotation_one_mul_rotation_neg_one :
    rotation 1 * rotation (-1) = 1 := by rw [← rotation_add]; norm_num

/-- On the nonzero plane, the upper adjacent Airy sector has principal
argument from `π/3` through `π`. -/
private theorem mem_sector_one_iff_arg_ge {z : ℂ} (hz : z ≠ 0) :
    z ∈ sector 1 ↔ Real.pi / 3 ≤ arg z := by
  rw [mem_sector, abs_le]
  constructor
  · intro h
    have H := arg_mul (rotation_ne_zero (-1)) (mul_ne_zero (rotation_ne_zero 1) hz)
      (by rw [arg_rotation_neg_one]; exact ⟨by linarith [h.1, Real.pi_pos],
        by linarith [h.2]⟩)
    rw [← mul_assoc, mul_comm (rotation (-1)), rotation_one_mul_rotation_neg_one, one_mul,
      arg_rotation_neg_one] at H
    linarith [h.1]
  · intro h
    have H := arg_mul (rotation_ne_zero 1) hz (by
      rw [arg_rotation_one]
      exact ⟨by linarith [h, Real.pi_pos], by linarith [arg_le_pi z, Real.pi_pos]⟩)
    rw [H, arg_rotation_one]
    exact ⟨by linarith, by linarith [arg_le_pi z]⟩

/-- The principal three-halves power of the first Airy rotation equals minus one. -/
private theorem cpow_rotation_one_three_div_two :
    (rotation 1) ^ (3 / 2 : ℂ) = -1 := by
  rw [cpow_def_of_ne_zero (rotation_ne_zero 1), log_rotation_one,
    show -(2 * (Real.pi : ℂ) * I / 3) * (3 / 2 : ℂ) = -(Real.pi * I) by ring,
    exp_neg, exp_pi_mul_I]
  norm_num

/-- The real part of the three-halves power vanishes on the ray of argument `-π/3`. -/
private theorem cpow_three_div_two_re_eq_zero_of_arg {z : ℂ} (hz : arg z = -(Real.pi / 3)) :
    (z ^ (3 / 2 : ℂ)).re = 0 := by
  rw [cpow_three_div_two_re]
  have h := norm_mul_cos_arg z
  rw [hz, Real.cos_neg, Real.cos_pi_div_three] at h
  have h' : 2 * z.re - ‖z‖ = 0 := by linarith
  rw [h', mul_zero]

/-- The real part of the principal three-halves power vanishes at argument `π`. -/
private theorem cpow_three_div_two_re_eq_zero_of_arg_pi {z : ℂ} (hz : arg z = Real.pi) :
    (z ^ (3 / 2 : ℂ)).re = 0 := by
  have h := norm_mul_cos_arg z
  rw [hz, Real.cos_pi] at h
  rw [cpow_three_div_two_re, show (‖z‖ + z.re) / 2 = 0 by linarith, Real.sqrt_zero, zero_mul]

/-- Adjacent Airy weights are reciprocal on the union of their own sectors. -/
private theorem weight_zero_mul_weight_one {z : ℂ} (hz : z ∈ sector 0 ∪ sector 1) :
    weight 0 z * weight 1 z = 1 := by
  by_cases hn : z = 0
  · subst z
    simp [weight, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]
  have harg : -(Real.pi / 3) ≤ arg z := by
    rcases hz with h | h
    · have h' : |arg z| ≤ Real.pi / 3 := by
        simpa only [mem_sector, rotation_zero, one_mul] using h
      exact (abs_le.mp h').1
    · linarith [(mem_sector_one_iff_arg_ge hn).mp h, Real.pi_pos]
  have hc : ((rotation 1 * z) ^ (3 / 2 : ℂ)).re = -(z ^ (3 / 2 : ℂ)).re := by
    rcases harg.eq_or_lt with he | hlt
    · have hcut := arg_mul_of_le_neg_pi (x := rotation 1) (y := z) (by
        rw [arg_rotation_one, ← he]
        linarith)
      rw [arg_rotation_one, ← he] at hcut
      rw [cpow_three_div_two_re_eq_zero_of_arg he.symm,
        cpow_three_div_two_re_eq_zero_of_arg_pi (by linarith [hcut]), neg_zero]
    · rw [mul_cpow (by rw [arg_rotation_one]; exact
        ⟨by linarith, by linarith [arg_le_pi z, Real.pi_pos]⟩),
        cpow_rotation_one_three_div_two, neg_one_mul, neg_re]
  have he : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
  simp only [weight, rotation_zero, one_mul, he, re_ofReal_mul, hc]
  rw [← Real.exp_add, show (2 / 3 : ℝ) * (z ^ (3 / 2 : ℂ)).re +
    (2 / 3 : ℝ) * -(z ^ (3 / 2 : ℂ)).re = 0 by ring, Real.exp_zero]

/-- The scaled physical lift has the rotated square and the Airy phase as its cube. -/
theorem sq_and_cube_scaled_lift {u v z p : ℂ} (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) (hR : rotation j * v ≠ 0) (hp : p ^ 2 = z) :
    let R := rotation j * v
    ((u / R) * p) ^ 2 = rotation j * (v * z) ∧
      ((u / R) * p) ^ 3 = u * z * p := by
  intro R
  have hRn : R ≠ 0 := hR
  have hR3 : R ^ 3 = u ^ 2 := by rw [mul_pow, rotation_pow_three, one_mul, hscale]
  have hζ : rotation j * (v * z) = R * z := (mul_assoc _ _ _).symm
  have hsq : (u / R * p) ^ 2 = rotation j * (v * z) := by
    rw [mul_pow, hp, div_pow, ← hR3, hζ]
    field_simp [hR]
  refine ⟨hsq, ?_⟩
  rw [pow_succ, hsq, hζ]
  field_simp [hRn]

/-- The Airy weight decreases when the real part of its phase decreases. -/
theorem antitone_weight_of_antitone_real_phase (j : ℤ) {z : ℝ → ℂ} {s : Set ℝ}
    (h : AntitoneOn (fun t => ((rotation j * z t) ^ (3 / 2 : ℂ)).re) s) :
    AntitoneOn (fun t => weight j (z t)) s := by
  intro a ha b hb hab
  change weight j (z b) ≤ weight j (z a)
  have he : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
  simp only [weight, he, re_ofReal_mul, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (h ha hb hab) (by norm_num)

/-- The progressive continued lift is the principal square root after rotation
and scaling, with the corresponding principal three-halves phase. -/
theorem eq_sqrt_and_re_phase_on_progressive_path
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) {γ p : ℝ → ℂ}
    (hγne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0)
    (hp : ContinuousOn p (Icc 0 1)) (hroot : ∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hsector : |arg (rotation j * (v * γ 0))| < Real.pi / 3)
    (hphase : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1)) :
    let ζ := fun t => rotation j * (v * γ t)
    (∀ t ∈ Icc (0 : ℝ) 1,
      p t = (rotation j * v / u) * sqrt (ζ t) ∧ (γ t ≠ 0 → ζ t ∈ slitPlane)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (ζ t ^ (3 / 2 : ℂ)).re = (u * γ t * p t).re := by
  intro ζ
  let R := rotation j * v
  have hv : v ≠ 0 := by
    intro hv₀
    rw [hv₀, zero_pow (by decide : 3 ≠ 0)] at hscale
    exact (pow_ne_zero 2 hu) hscale.symm
  have hR : R ≠ 0 := mul_ne_zero (rotation_ne_zero j) hv
  let w := fun t => (u / R) * p t
  have hw : ContinuousOn w (Icc 0 1) := continuousOn_const.mul hp
  have hsquare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ^ 2 = ζ t :=
    (sq_and_cube_scaled_lift hscale j hR (hroot t ht)).1
  have hcube (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ^ 3 = u * γ t * p t :=
    (sq_and_cube_scaled_lift hscale j hR (hroot t ht)).2
  have hζ (t : ℝ) (ht : γ t ≠ 0) : ζ t ≠ 0 := mul_ne_zero (rotation_ne_zero j) (mul_ne_zero hv ht)
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hζ0 := hζ 0 (hγne 0 ⟨le_rfl, zero_lt_one⟩)
  have hinitial : w 0 = sqrt (ζ 0) := by
    apply mul_left_cancel₀ hζ0
    calc
      ζ 0 * w 0 = w 0 ^ 3 := by rw [pow_succ, hsquare 0 h0]
      _ = ζ 0 ^ (3 / 2 : ℂ) := (hcube 0 h0).trans hphase
      _ = ζ 0 * sqrt (ζ 0) := by rw [← sqrt_pow_three_eq_cpow, pow_succ, sq_sqrt]
  have hζp : 0 < (ζ 0).re := by
    exact ((abs_arg_lt_pi_div_two_iff.mp
      (hsector.trans (by linarith [Real.pi_pos]))).resolve_right hζ0)
  have hw0 : 0 < (w 0).re := by
    rw [hinitial, sqrt_re_pos_iff]
    exact Or.inl hζp
  have hwpos (t : ℝ) (ht : t ∈ Icc 0 1) (hne : γ t ≠ 0) : w t ≠ 0 := by
    intro he
    exact hζ t hne (by rw [← hsquare t ht, he]; norm_num)
  have hwne (t : ℝ) (ht : t ∈ Ico 0 1) : w t ≠ 0 :=
    hwpos t (Ico_subset_Icc_self ht) (hγne t ht)
  have hwa : AntitoneOn (fun t => (w t ^ 3).re) (Icc 0 1) := by
    intro a ha b hb hab
    simpa only [hcube _ hb, hcube _ ha] using hprogressive ha hb hab
  have hws (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t = sqrt (ζ t) := by
    rw [← hsquare t ht]
    exact eq_sqrt_of_antitone_re_cube hw hw0 hwa hwne ht
  have hphase' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ζ t ^ (3 / 2 : ℂ)).re = (u * γ t * p t).re := by
    rw [← sqrt_pow_three_eq_cpow, ← hws t ht, hcube t ht]
  refine ⟨fun t ht => ⟨?_, ?_⟩, hphase'⟩
  · rw [← hws t ht]
    change p t = (R / u) * (u / R * p t)
    field_simp [hu, hR]
  · intro hn
    rw [← sqrt_re_pos_iff, ← hws t ht]
    exact re_pos_of_antitone_re_cube hw hw0 hwa hwne ht (hwpos t ht hn)

/-- The central Airy sector is the region where the real part reaches half
the modulus. -/
private theorem mem_sector_zero_iff_norm_le (z : ℂ) :
    z ∈ sector 0 ↔ ‖z‖ ≤ 2 * z.re := by
  by_cases hz : z = 0
  · subst z
    simp [mem_sector]; positivity
  have hnorm := norm_mul_cos_arg z
  have hn := norm_pos_iff.mpr hz
  simp only [mem_sector, rotation_zero, one_mul]
  constructor
  · intro h
    have hc : Real.cos (Real.pi / 3) ≤ Real.cos |arg z| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
    rw [Real.cos_pi_div_three, Real.cos_abs] at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hn.le]
  · intro h
    by_contra! h'
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ Real.pi / 3 by positivity)
      (abs_le.mpr ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩) h'
    rw [Real.cos_pi_div_three, Real.cos_abs] at hc
    nlinarith [mul_lt_mul_of_pos_left hc hn]

/-- On the slit plane together with zero, the central Airy sector consists of points whose
principal three-halves power has nonnegative real part. -/
private theorem mem_sector_zero_iff_cpow_re_nonneg {z : ℂ} (hz : z ∈ slitPlane ∨ z = 0) :
    z ∈ sector 0 ↔ 0 ≤ (z ^ (3 / 2 : ℂ)).re := by
  rcases hz with hz | rfl
  · have hs : 0 < Real.sqrt ((‖z‖ + z.re) / 2) := by
      rw [← cpow_inv_two_re, ← Complex.sqrt]
      exact (sqrt_re_pos_iff z).mpr hz
    rw [mem_sector_zero_iff_norm_le, cpow_three_div_two_re, mul_nonneg_iff_of_pos_left hs,
      sub_nonneg]
  · simp [mem_sector, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]; positivity

/-- A progressive path on the three-halves principal branch reaches the upper
adjacent sector only by staying in the union of that sector with the central one. -/
private theorem mem_sector_union_one_on_progressive_path {z : ℝ → ℂ}
    (hc : ContinuousOn z (Icc 0 1))
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ slitPlane ∨ z t = 0)
    (hphase : AntitoneOn (fun t => (z t ^ (3 / 2 : ℂ)).re) (Icc 0 1))
    (hend : z 1 ∈ sector 0 ∪ sector 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ sector 0 ∪ sector 1 := by
  intro t ht
  by_cases ht0 : z t ∈ sector 0
  · exact Or.inl ht0
  have htn : (z t ^ (3 / 2 : ℂ)).re < 0 :=
    (not_le.mp ((mem_sector_zero_iff_cpow_re_nonneg (hslit t ht)).not.mp ht0))
  have hn (s : ℝ) (hs : s ∈ Icc t 1) : z s ∉ sector 0 := by
    have hs' : s ∈ Icc 0 1 := ⟨ht.1.trans hs.1, hs.2⟩
    exact (mem_sector_zero_iff_cpow_re_nonneg (hslit s hs')).not.mpr
      (not_le.mpr ((hphase ht hs' hs.1).trans_lt htn))
  have hnonzero (s : ℝ) (hs : s ∈ Icc t 1) : z s ≠ 0 := by
    intro he
    exact hn s hs (by simp [he, mem_sector]; positivity)
  have him (s : ℝ) (hs : s ∈ Icc t 1) : (z s).im ≠ 0 := by
    intro hzero
    have H := (hslit s ⟨ht.1.trans hs.1, hs.2⟩).resolve_right (hnonzero s hs)
    have hre : 0 < (z s).re := H.resolve_right (not_ne_iff.mpr hzero)
    have ha := arg_eq_zero_iff.mpr ⟨hre.le, hzero⟩
    exact hn _ hs (by simpa only [mem_sector, rotation_zero, one_mul, ha, abs_zero] using
      (show 0 ≤ Real.pi / 3 by positivity))
  have h1 := right_mem_Icc.mpr ht.2
  have harg1 := (mem_sector_one_iff_arg_ge (hnonzero 1 h1)).mp (hend.resolve_left (hn 1 h1))
  have hi1 := lt_of_le_of_ne (arg_nonneg_iff.mp (by linarith [Real.pi_pos] :
    0 ≤ arg (z 1))) (Ne.symm (him 1 h1))
  have hit : 0 < (z t).im := by
    by_contra! H
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.2
      ((continuous_im.comp_continuousOn hc).mono (Icc_subset_Icc_left ht.1)) ⟨H, hi1.le⟩
    exact him _ hs he
  have htθ := arg_nonneg_iff.mpr hit.le
  have htθ' : ¬ |arg (z t)| ≤ Real.pi / 3 := by
    simpa only [mem_sector, rotation_zero, one_mul] using ht0
  apply Or.inr
  apply (mem_sector_one_iff_arg_ge (hnonzero t (left_mem_Icc.mpr ht.2))).mpr
  rw [abs_of_nonneg htθ] at htθ'
  exact (not_le.mp htθ').le

/-- A progressive path avoiding the cut and ending in sectors `-1` or `0` stays in their union. -/
private theorem mem_sector_union_neg_one_on_progressive_path {z : ℝ → ℂ}
    (hc : ContinuousOn z (Icc 0 1))
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ slitPlane ∨ z t = 0)
    (hphase : AntitoneOn (fun t => (z t ^ (3 / 2 : ℂ)).re) (Icc 0 1))
    (hend : z 1 ∈ sector (-1) ∪ sector 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ sector (-1) ∪ sector 0 := by
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : star (z t) ∈ slitPlane ∨ star (z t) = 0 := by
    rcases hslit t ht with h | h
    · exact Or.inl (by simpa only [slitPlane, mem_ofPred_eq, star_def, conj_re, conj_im,
        neg_ne_zero] using h)
    · exact Or.inr (by rw [h, star_zero])
  have hf : ContinuousOn (fun t => star (z t)) (Icc (0 : ℝ) 1) :=
    continuous_star.comp_continuousOn hc
  have hpr : AntitoneOn (fun t => (star (z t) ^ (3 / 2 : ℂ)).re) (Icc 0 1) := by
    simpa only [cpow_three_div_two_conj_re] using hphase
  have he : star (z 1) ∈ sector 0 ∪ sector 1 := by
    simpa only [mem_union, mem_sector_star, neg_zero] using hend.symm
  intro t ht
  have H := mem_sector_union_one_on_progressive_path hf hz hpr he t ht
  simpa only [mem_union, mem_sector_star, neg_zero] using H.symm

/-- Rotation and conjugation reduce reciprocity on either adjacent sector to
the sector pair with indices zero and one. -/
private theorem weight_mul_weight_adjacent {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) :
    weight j z * weight (j - σ) z = 1 := by
  let Z := rotation j * z
  have h0 : weight 0 Z = weight j z := by simpa only [zero_add] using weight_rotation_mul 0 j z
  have h1 : weight (-σ) Z = weight (j - σ) z := by
    simpa only [sub_eq_add_neg, add_comm] using weight_rotation_mul (-σ) j z
  have hmem : Z ∈ sector 0 ∪ sector (-σ) := by
    change rotation j * z ∈ _
    rw [mem_union, mem_sector_rotation_mul, mem_sector_rotation_mul, zero_add,
      show -σ + j = j - σ by ring]
    exact hz
  rw [← h0, ← h1]
  rcases hσ with rfl | rfl
  · have hmem' : star Z ∈ sector 0 ∪ sector 1 := by
      simpa only [mem_union, mem_sector_star, neg_zero] using hmem
    have H := weight_zero_mul_weight_one hmem'
    have hZ0 := (rotation_conjugation 0 Z).2.2.2.1
    have hZ1 := (rotation_conjugation 1 Z).2.2.2.1
    rw [hZ0, hZ1, neg_zero] at H
    exact H
  · simpa only [neg_neg] using weight_zero_mul_weight_one (by simpa only [neg_neg] using hmem)

/-- The path ending in either adjacent modulus sector stays within the
corresponding sector pair. -/
theorem mem_sector_pair_on_progressive_path
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {γ p : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0)
    (hp : ContinuousOn p (Icc 0 1)) (hroot : ∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hsector : |arg (rotation j * (v * γ 0))| < Real.pi / 3)
    (hphase : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1))
    (hend : v * γ 1 ∈ sector j ∪ sector (j - σ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, v * γ t ∈ sector j ∪ sector (j - σ) := by
  obtain ⟨hlift, hphase'⟩ := eq_sqrt_and_re_phase_on_progressive_path hu hscale j
    hγne hp hroot hsector hphase hprogressive
  let Z := fun t => rotation j * (v * γ t)
  have hc : ContinuousOn Z (Icc (0 : ℝ) 1) := continuousOn_const.mul (continuousOn_const.mul hγ)
  have hslit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Z t ∈ slitPlane ∨ Z t = 0 := by
    rcases eq_or_ne (γ t) 0 with hz | hz
    · exact Or.inr (by simp [Z, hz])
    · exact Or.inl ((hlift t ht).2 hz)
  have ha : AntitoneOn (fun t => (Z t ^ (3 / 2 : ℂ)).re) (Icc 0 1) := by
    intro a ha b hb hab
    change (Z b ^ (3 / 2 : ℂ)).re ≤ (Z a ^ (3 / 2 : ℂ)).re
    rw [hphase' b hb, hphase' a ha]
    exact hprogressive ha hb hab
  have hmem (t : ℝ) : Z t ∈ sector 0 ∪ sector (-σ) ↔
      v * γ t ∈ sector j ∪ sector (j - σ) := by
    change rotation j * (v * γ t) ∈ _ ↔ _
    rw [mem_union, mem_sector_rotation_mul, mem_sector_rotation_mul, zero_add,
      show -σ + j = j - σ by ring]
    rfl
  intro t ht
  apply (hmem t).mp
  have hE := (hmem 1).mpr hend
  rcases hσ with rfl | rfl
  · rw [union_comm] at hE ⊢
    exact mem_sector_union_neg_one_on_progressive_path hc hslit ha hE t ht
  · simpa only [neg_neg] using mem_sector_union_one_on_progressive_path hc hslit ha
      (by simpa only [neg_neg] using hE) t ht

/-- The two equivalent weighted positions in the adjacent modulus have
reciprocal weights on the progressive sector pair. -/
private theorem adjacent_weighted_pairs_eq_reciprocal {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) {F : ℤ → ℂ}
    (hF : ∀ j, F (j + 3) = F j) :
    (weight (j + σ + 1) z * ‖F (j + σ + 1)‖) ^ 2 +
      (weight (j + σ - 1) z * ‖F (j + σ - 1)‖) ^ 2 =
    (weight j z * ‖F j‖) ^ 2 + (‖F (j - σ)‖ / weight j z) ^ 2 := by
  have hweight (k : ℤ) : weight (k + 3) z = weight k z := by
    rw [weight_def, weight_def, rotation_add_three]
  have hw : weight (j - σ) z = 1 / weight j z := by
    apply (eq_div_iff (weight_pos j z).ne').mpr
    rw [mul_comm]
    exact weight_mul_weight_adjacent hσ hz
  rw [div_eq_mul_inv, ← one_div, mul_comm ‖F (j - σ)‖, ← hw]
  rcases hσ with rfl | rfl
  · rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j - 1 + 3 by ring,
      hweight, hF, add_comm]
  · rw [show j + -1 + 1 = j by ring, show j - -1 = j + 1 by ring,
      ← show (j + -1 - 1) + 3 = j + 1 by ring, hweight, hF]

/-- The squared adjacent modulus is a sum of squares with reciprocal Airy weights. -/
private theorem modulus_sq_eq_reciprocal_pair {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) :
    modulus (j + σ) z ^ 2 = (weight j z * ‖solution j z‖) ^ 2 +
      (‖solution (j - σ) z‖ / weight j z) ^ 2 := by
  rw [modulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact adjacent_weighted_pairs_eq_reciprocal (F := fun k => solution k z) hσ hz
    (fun _ => by simp only [solution_def, rotation_add_three])

/-- The squared adjacent derivative modulus is a sum of squared derivatives with reciprocal
weights. -/
private theorem derivativeModulus_sq_eq_reciprocal_pair {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) :
    derivativeModulus (j + σ) z ^ 2 = (weight j z * ‖derivative j z‖) ^ 2 +
      (‖derivative (j - σ) z‖ / weight j z) ^ 2 := by
  rw [derivativeModulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact adjacent_weighted_pairs_eq_reciprocal (F := fun k => derivative k z) hσ hz
    (fun _ => by simp only [derivative_def, rotation_add_three])

/-- The value kernel is controlled by the weighted moduli at its two arguments. -/
theorem norm_greenKernel_le {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z t : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) (ht : t ∈ sector j ∪ sector (j - σ))
    (hE : weight j z ≤ weight j t) :
    ‖solution j t * solution (j - σ) z - solution (j - σ) t * solution j z‖ ≤
      modulus (j + σ) z * modulus (j + σ) t * (weight j t / weight j z) := by
  have h := norm_cross_mul_sub_le_weighted (a := solution j z) (b := solution (j - σ) z)
    (c := solution j t) (d := solution (j - σ) t) (weight_pos j z) hE
    ((envelope_properties (j + σ)).2.2.2 z).1.le ((envelope_properties (j + σ)).2.2.2 t).1.le
    (modulus_sq_eq_reciprocal_pair hσ hz).symm (modulus_sq_eq_reciprocal_pair hσ ht).symm
  rw [← norm_neg (solution j t * solution (j - σ) z - solution (j - σ) t * solution j z),
    show -(solution j t * solution (j - σ) z - solution (j - σ) t * solution j z) =
      solution j z * solution (j - σ) t - solution (j - σ) z * solution j t by ring]
  exact h

/-- The differentiated kernel uses the derivative modulus at its evaluation point. -/
theorem norm_greenKernel_derivative_le {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z t : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) (ht : t ∈ sector j ∪ sector (j - σ))
    (hE : weight j z ≤ weight j t) :
    ‖solution j t * derivative (j - σ) z - solution (j - σ) t * derivative j z‖ ≤
      derivativeModulus (j + σ) z * modulus (j + σ) t * (weight j t / weight j z) := by
  have h := norm_cross_mul_sub_le_weighted (a := derivative j z) (b := derivative (j - σ) z)
    (c := solution j t) (d := solution (j - σ) t) (weight_pos j z) hE
    ((envelope_properties (j + σ)).2.2.2 z).2.le ((envelope_properties (j + σ)).2.2.2 t).1.le
    (derivativeModulus_sq_eq_reciprocal_pair hσ hz).symm (modulus_sq_eq_reciprocal_pair hσ ht).symm
  rw [← norm_neg (solution j t * derivative (j - σ) z - solution (j - σ) t * derivative j z),
    show -(solution j t * derivative (j - σ) z - solution (j - σ) t * derivative j z) =
      derivative j z * solution (j - σ) t - derivative (j - σ) z * solution j t by ring]
  exact h

/-- The two defining error suprema bound the densities on the progressive sector pair. -/
theorem error_densities_le_on_pair {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ sector j ∪ sector (j - σ)) :
    Real.pi * Real.sqrt ‖z‖ * modulus (j + σ) z ^ 2 ≤ firstErrorConstant ∧
      Real.pi * weight j z * modulus (j + σ) z * Real.sqrt ‖z‖ * ‖solution j z‖ ≤
        secondErrorConstant := by
  have hs : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hj : j + σ + -σ = j := by ring
  have hp (k : ℤ) : sector (k + 3) = sector k := by simp only [sector, rotation_add_three]
  have hmem : z ∈ sector (j + σ - 1) ∪ sector (j + σ + 1) := by
    rcases hσ with rfl | rfl
    · rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = (j - 1) + 3 by ring, hp]
      exact hz
    · have he : sector (j + -1 - 1) = sector (j - -1) := by
        rw [← hp (j + -1 - 1), show j + -1 - 1 + 3 = j - -1 by ring]
      rw [show j + -1 + 1 = j by ring, he, union_comm]
      exact hz
  obtain ⟨hb₁, he₁, hs₂⟩ := errorConstant_bounds.2.2 (j + σ)
  obtain ⟨hb₂, he₂⟩ := hs₂ (-σ) hs
  rw [hj] at hb₂ he₂
  exact ⟨he₁ ▸ le_csSup hb₁ ⟨z, hmem, rfl⟩, he₂ ▸ le_csSup hb₂ ⟨z, hmem, rfl⟩⟩

/-- The rotated Airy solution is entire. -/
theorem analyticOnNhd_solution_univ (j : ℤ) : AnalyticOnNhd ℂ (solution j) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  exact ((isAirySolution_solution j).hasDerivAt z).differentiableAt.differentiableWithinAt

/-- The derivative of a scaled Airy solution carries the scale factor. -/
theorem hasDerivAt_scaled_solution (j : ℤ) (v z : ℂ) :
    HasDerivAt (fun z => solution j (v * z)) (v * derivative j (v * z)) z := by
  have H := (isAirySolution_solution j).hasDerivAt (v * z)
  have H' := H.comp z ((hasDerivAt_id z).const_mul v)
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using H'

/-- The scaled Airy solution solves the comparison equation with coefficient `u² z`. -/
theorem deriv_deriv_scaled_solution {u v : ℂ} (hv : v ^ 3 = u ^ 2) (j : ℤ) (z : ℂ) :
    deriv (deriv (fun z => solution j (v * z))) z = (u ^ 2 * z) * solution j (v * z) := by
  have hder : deriv (fun z => solution j (v * z)) = fun z => v * derivative j (v * z) :=
    funext fun _ => (hasDerivAt_scaled_solution j v _).deriv
  have H := ((isAirySolution_solution j).hasDerivAt_deriv (v * z)).comp z
    ((hasDerivAt_id z).const_mul v)
  have H' : HasDerivAt (fun z => v * derivative j (v * z))
      (v * (v * z * solution j (v * z) * (v * 1))) z := H.const_mul v
  rw [hder, H'.deriv, ← hv]
  ring

/-- The adjacent Airy Wronskian has norm `‖v‖/(2π)` after scaling. -/
theorem norm_wronskian_scaled_solution {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (v z : ℂ) :
    ‖solution j (v * z) * deriv (fun z => solution (j - σ) (v * z)) z -
      deriv (fun z => solution j (v * z)) z * solution (j - σ) (v * z)‖ =
      ‖v‖ / (2 * Real.pi) := by
  rw [(hasDerivAt_scaled_solution (j - σ) v z).deriv, (hasDerivAt_scaled_solution j v z).deriv,
    show solution j (v * z) * (v * derivative (j - σ) (v * z)) -
      v * derivative j (v * z) * solution (j - σ) (v * z) =
      v * (solution j (v * z) * derivative (j - σ) (v * z) -
        derivative j (v * z) * solution (j - σ) (v * z)) by ring, norm_mul]
  have H : ‖solution j (v * z) * derivative (j - σ) (v * z) -
      derivative j (v * z) * solution (j - σ) (v * z)‖ = 1 / (2 * Real.pi) := by
    rcases hσ with rfl | rfl
    · rw [← norm_neg, neg_sub]
      have hr := norm_wronskian_solution_adjacent (j - 1) (v * z)
      rw [sub_add_cancel] at hr
      rw [mul_comm (derivative j _), mul_comm (solution j _)]
      exact hr
    · simpa only [sub_neg_eq_add] using norm_wronskian_solution_adjacent j (v * z)
  rw [H]
  ring

/-- Equality of the Airy scaling parameters fixes their positive norm scales. -/
theorem norm_scale_relations {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) :
    0 < ‖v‖ ∧ ‖v‖ = ‖u‖ ^ (2 / 3 : ℝ) ∧ ‖v‖ * Real.sqrt ‖v‖ = ‖u‖ := by
  have hn : ‖v‖ ^ 3 = ‖u‖ ^ 2 := by simpa only [norm_pow] using congrArg norm hscale
  have hu₀ := norm_pos_iff.mpr hu
  have hv : 0 < ‖v‖ := by
    by_contra! h
    have hz : ‖v‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz] at hn
    norm_num at hn
    nlinarith
  refine ⟨hv, ?_, ?_⟩
  · have H := congrArg (fun x : ℝ => x ^ (1 / 3 : ℝ)) hn
    rw [← Real.rpow_natCast ‖v‖ 3, ← Real.rpow_mul hv.le,
      show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu₀.le,
      show (↑(2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] at H
    exact H
  · have H : (‖v‖ * Real.sqrt ‖v‖) ^ 2 = ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv.le, ← pow_succ, hn]
    exact (sq_eq_sq_iff_eq_or_eq_neg).mp H |>.resolve_right (by
      intro H; linarith [mul_nonneg hv.le (Real.sqrt_nonneg ‖v‖)])

/-- The physical square root on the rotated slit domain. -/
@[expose] def scaledRoot (u v : ℂ) (j : ℤ) (z : ℂ) : ℂ :=
  (rotation j * v / u) * sqrt (rotation j * (v * z))

/-- Squaring the rotated and rescaled physical root recovers its argument. -/
theorem scaledRoot_sq {u v : ℂ} (hu : u ≠ 0) (hv : v ^ 3 = u ^ 2)
    (j : ℤ) (z : ℂ) : scaledRoot u v j z ^ 2 = z := by
  rw [scaledRoot, mul_pow, sq_sqrt, div_pow]
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hu), ← hv]
  calc
    _ = rotation j ^ 3 * v ^ 3 * z := by ring
    _ = _ := by rw [rotation_pow_three, one_mul, mul_comm]

/-- The rescaled physical root is analytic wherever the rotated argument avoids the cut. -/
theorem analyticOnNhd_scaledRoot (u v : ℂ) (j : ℤ) :
    AnalyticOnNhd ℂ (scaledRoot u v j) {z | rotation j * (v * z) ∈ slitPlane} := by
  intro z hz
  have H : AnalyticAt ℂ (fun w : ℂ => rotation j * (v * w)) z :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const.mul (H.cpow analyticAt_const hz)

/-- Differentiating a coefficient times the scaled root yields its weighted Euler derivative. -/
theorem deriv_scaledRoot_mul_euler {u v : ℂ} (hu : u ≠ 0) (hv : v ^ 3 = u ^ 2)
    (j : ℤ) {z : ℂ} (hz : rotation j * (v * z) ∈ slitPlane) {B : ℂ → ℂ}
    (hB : AnalyticAt ℂ B z) :
    2 * scaledRoot u v j z * deriv (fun w => scaledRoot u v j w * B w) z =
      B z + 2 * z * deriv B z := by
  let p := scaledRoot u v j
  have hp := (analyticOnNhd_scaledRoot u v j z hz).differentiableAt.hasDerivAt
  have hsq : (fun w => p w ^ 2) = id := funext (scaledRoot_sq hu hv j)
  have he : 2 * p z * deriv p z = 1 := by
    have h := (hp.fun_pow 2).deriv
    rw [hsq] at h
    change deriv (fun z : ℂ => z) z = _ at h
    rw [deriv_id''] at h
    norm_num at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h.symm
  have hPB := (hp.fun_mul hB.differentiableAt.hasDerivAt).deriv
  change 2 * p z * _ = _
  rw [hPB]
  calc
    _ = (2 * p z * deriv p z) * B z + 2 * p z ^ 2 * deriv B z := by ring
    _ = _ := by rw [he, scaledRoot_sq hu hv, one_mul]

/-- Holomorphy of a truncated complex Airy expansion follows from the
coefficient smoothness and the entire Airy factor. -/
theorem analyticOnNhd_turningPointPartialSum {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (j : ℤ) (u v : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (turningPointPartialSum A B (solution j) u v n) D := by
  have hC := analyticOnNhd_solution_univ j
  have harg : AnalyticOnNhd ℂ (fun z : ℂ => v * z) D := analyticOnNhd_const.mul analyticOnNhd_id
  have hA (s : ℕ) : AnalyticOnNhd ℂ (A s) D :=
    ((hcoeff.2.1 s).1.differentiableOn (by simp)).analyticOnNhd hD
  have hB (s : ℕ) : AnalyticOnNhd ℂ (B s) D :=
    ((hcoeff.2.1 s).2.differentiableOn (by simp)).analyticOnNhd hD
  let X := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let Y := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  have hX : AnalyticOnNhd ℂ X D := by
    have H := DifferentiableOn.sum (u := Finset.range (n + 1)) fun s _ =>
      (hA s).differentiableOn.div_const (u ^ (2 * s))
    rw [show X = ∑ s ∈ Finset.range (n + 1), fun z => A s z / u ^ (2 * s) by
      funext z; simp only [X, Finset.sum_apply]]
    exact H.analyticOnNhd hD
  have hY : AnalyticOnNhd ℂ Y D := by
    have H := DifferentiableOn.sum (u := Finset.range n) fun s _ =>
      (hB s).differentiableOn.div_const (u ^ (2 * s))
    rw [show Y = ∑ s ∈ Finset.range n, fun z => B s z / u ^ (2 * s) by
      funext z; simp only [Y, Finset.sum_apply]]
    exact H.analyticOnNhd hD
  have hC₀ := hC.comp harg (mapsTo_univ _ _)
  have hC₁ := hC.deriv.comp harg (mapsTo_univ _ _)
  change AnalyticOnNhd ℂ (fun z => solution j (v * z) * X z +
    v / u ^ 2 * deriv (solution j) (v * z) * Y z) D
  exact (hC₀.mul hX).add ((analyticOnNhd_const.mul hC₁).mul hY)

end ComplexAiry

end DLMF.AsymptoticApproximations
