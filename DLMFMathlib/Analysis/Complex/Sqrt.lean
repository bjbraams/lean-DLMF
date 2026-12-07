/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import DLMFMathlib.Analysis.Complex.SlitDisc
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Separation.Connected

/-!
# Branch and scaling identities for the principal square root

The principal complex square root is characterized by its square and positive real part.
Its imaginary sign follows the half-plane. Nonnegative real factors preserve the selected branch,
including on the cut, by Mathlib's formula `Complex.sqrt_eq_real_add_ite`.

## Main results

* `sqrt_ofReal_mul`: `√(r z) = √r √z` for real `r ≥ 0`.

The root-uniqueness and sign arguments use `Complex.sq_sqrt` and
`Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.

* `sqrt_eq_of_sq_eq_of_re_pos`: uniqueness in the open right half-plane.
* `sqrt_im_nonpos_of_im_neg`: the imaginary sign on the lower half-plane.
* `eq_sqrt_of_antitone_re_cube`: the principal branch is preserved on progressive paths.
* `exists_analyticOnNhd_factor_of_sq_mul_eq_sub_pow`: an analytic unit factor for a
  continuous square-root branch on a rotated slit disc.

TauCeti's `exists_differentiableOn_pow_eq` constructs a holomorphic root on a simply
connected disc (`TauCeti.Analysis.Complex.BranchLogRoot` and
`TauCeti.Analysis.Convex.SimplyConnected`). Path connectivity of the slit disc and Mathlib's
finite-image criterion then fix the supplied continuous branch's sign.
-/

public section

open Set Filter Metric
open scoped Real Topology
noncomputable section

namespace Complex
/-- A nonnegative real factor scales the principal complex square root without changing its
branch. -/
lemma sqrt_ofReal_mul {a : ℝ} (ha : 0≤a) (w : ℂ) :
    sqrt ((a:ℂ)*w) = (Real.sqrt a:ℂ)*sqrt w := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  rw [sqrt_eq_real_add_ite, sqrt_eq_real_add_ite]
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, mul_im, add_zero, mul_nonneg_iff_of_pos_left ha]
  rw [show (a*‖w‖+a*w.re)/2 = a*((‖w‖+w.re)/2) by ring,
    show (a*‖w‖-a*w.re)/2 = a*((‖w‖-w.re)/2) by ring,
    Real.sqrt_mul ha.le, Real.sqrt_mul ha.le]
  simp only [ofReal_mul]
  ring

/-- Characterization of the principal square root by a root with positive real part. -/
lemma sqrt_eq_of_sq_eq_of_re_pos {a w : ℂ} (hw : w^2 = a) (hre : 0 < w.re) :
    Complex.sqrt a = w := by
  have h1 := Complex.sq_sqrt a
  have h : (Complex.sqrt a - w)*(Complex.sqrt a + w) = 0 := by linear_combination h1 - hw
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hr : 0 ≤ (Complex.sqrt a).re := Complex.sqrt_re_nonneg a
    have : (Complex.sqrt a).re = -w.re := by
      have := congrArg Complex.re h; simp at this; linarith
    linarith

/-- Imaginary part of a principal square root in the lower half-plane. -/
lemma sqrt_im_nonpos_of_im_neg {w : ℂ} (h : w.im < 0) : (Complex.sqrt w).im ≤ 0 := by
  rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt h]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)


/-! The real part of the principal three-halves power is continuous across its cut. -/

/-- The real part of the principal power `z^(3/2)`, including the cut and zero. -/
theorem cpow_three_div_two_re (z : ℂ) :
    (z ^ (3 / 2 : ℂ)).re =
      Real.sqrt ((‖z‖ + z.re) / 2) * (2 * z.re - ‖z‖) := by
  let w := z ^ (2⁻¹ : ℂ)
  have hw : w ^ 2 = z := cpow_ofNat_inv_pow z 2
  have hcube : z ^ (3 / 2 : ℂ) = w ^ 3 := by
    dsimp only [w]
    rw [← cpow_nat_mul]
    congr 1
  have hreal : w.re = Real.sqrt ((‖z‖ + z.re) / 2) := cpow_inv_two_re z
  have hnonneg : 0 ≤ (‖z‖ + z.re) / 2 := by
    linarith [(neg_le_abs z.re).trans (abs_re_le_norm z)]
  have hsq : w.re ^ 2 = (‖z‖ + z.re) / 2 := by
    rw [hreal, Real.sq_sqrt hnonneg]
  have hsqre : w.re ^ 2 - w.im ^ 2 = z.re := by
    simpa only [pow_two, mul_re] using congrArg re hw
  rw [hcube, ← hreal]
  simp only [pow_succ, pow_zero, mul_re, mul_im, one_re, one_im]
  linear_combination 3 * w.re * hsqre - 2 * w.re * hsq

/-- The real part of the principal three-halves power is continuous across the cut. -/
theorem continuous_re_cpow_three_div_two :
    Continuous (fun z : ℂ => (z ^ (3 / 2 : ℂ)).re) := by
  simp_rw [cpow_three_div_two_re]
  fun_prop

/-- Conjugation preserves the real part of the principal three-halves power. -/
theorem cpow_three_div_two_conj_re (z : ℂ) :
    ((star z) ^ (3 / 2 : ℂ)).re = (z ^ (3 / 2 : ℂ)).re := by
  simp only [cpow_three_div_two_re, star_def, conj_re, norm_conj]

private theorem re_cube (z : ℂ) : (z ^ 3).re = z.re * (z.re ^ 2 - 3 * z.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]
  ring

/-- A continuous square-root lift that starts in the right half-plane cannot
reach the imaginary axis while the real part of its cube is decreasing, except
by reaching zero. -/
theorem re_pos_of_antitone_re_cube {w : ℝ → ℂ}
    (hw : ContinuousOn w (Icc 0 1)) (h₀ : 0 < (w 0).re)
    (hanti : AntitoneOn (fun t => (w t ^ 3).re) (Icc 0 1))
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, w t ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 1) (htne : w t ≠ 0) : 0 < (w t).re := by
  by_contra! h
  let Z := {s ∈ Icc (0 : ℝ) t | (w s).re = 0}
  have hwre := continuous_re.comp_continuousOn hw
  have hwim := continuous_im.comp_continuousOn hw
  have hc : ContinuousOn (fun s => (w s).re) (Icc (0 : ℝ) t) :=
    hwre.mono (Icc_subset_Icc_right ht.2)
  have hz : Z.Nonempty := by
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' ht.1 hc ⟨h, h₀.le⟩
    exact ⟨s, hs, hzero⟩
  have hcomp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ))))
      (fun _ hs => hs.1)
  obtain ⟨r, hr⟩ := hcomp.exists_isLeast hz
  have hrI : r ∈ Icc (0 : ℝ) t := hr.1.1
  have hR : (w r).re = 0 := hr.1.2
  have hrpos : 0 < r := lt_of_le_of_ne hrI.1 (by
    rintro rfl
    exact h₀.ne' hR)
  have hwr : w r ≠ 0 := by
    rcases hrI.2.eq_or_lt with rfl | hrlt
    · exact htne
    · exact hne _ ⟨hrI.1, hrlt.trans_le ht.2⟩
  have hi : (w r).im ≠ 0 := by
    intro he
    exact hwr (Complex.ext hR he)
  have hleft (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) : 0 < (w s).re := by
    by_contra! hs'
    obtain ⟨q, hq, hqz⟩ := intermediate_value_Icc' hs.1.le
      (hc.mono (Icc_subset_Icc_right (hs.2.le.trans hrI.2))) ⟨hs', h₀.le⟩
    exact (hq.2.trans_lt hs.2).not_ge (hr.2 ⟨Icc_subset_Icc_right
      (hs.2.le.trans hrI.2) hq, hqz⟩)
  let H := fun s => (w s).re ^ 2 - 3 * (w s).im ^ 2
  have hH : ContinuousOn H (Icc (0 : ℝ) t) :=
    ((hwre.pow 2).sub (continuousOn_const.mul (hwim.pow 2))).mono
      (Icc_subset_Icc_right ht.2)
  have hin : H r < 0 := by dsimp only [H]; rw [hR]; nlinarith [sq_pos_of_ne_zero hi]
  have : NeBot (𝓝[Ioo (0 : ℝ) r] r) := right_nhdsWithin_Ioo_neBot hrpos
  have hsub : Ioo (0 : ℝ) r ⊆ Icc (0 : ℝ) t := fun _ hs => ⟨hs.1.le, hs.2.le.trans hrI.2⟩
  have hcont := (hH r hrI).mono hsub
  have hmem : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) r] r, s ∈ Ioo (0 : ℝ) r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) r] r, H s < 0 :=
    hcont.tendsto (Iio_mem_nhds hin)
  obtain ⟨s, hs, hineq⟩ := (hmem.and hsmall).exists
  have hnr := hanti (show s ∈ Icc 0 1 from ⟨hs.1.le, hs.2.le.trans (hrI.2.trans ht.2)⟩)
    (Icc_subset_Icc_right ht.2 hrI) hs.2.le
  change (w r ^ 3).re ≤ (w s ^ 3).re at hnr
  rw [re_cube, re_cube, hR, zero_mul] at hnr
  exact (mul_neg_of_pos_of_neg (hleft s hs) hineq).not_ge hnr

/-- The cube of the principal square root is the principal three-halves power. -/
theorem sqrt_pow_three_eq_cpow (z : ℂ) : sqrt z ^ 3 = z ^ (3 / 2 : ℂ) := by
  rw [Complex.sqrt, ← cpow_nat_mul]
  congr 1

/-- A progressive square-root lift that starts in the principal branch stays
there, including a possible zero at the terminal point. -/
theorem eq_sqrt_of_antitone_re_cube {w : ℝ → ℂ}
    (hw : ContinuousOn w (Icc 0 1)) (h₀ : 0 < (w 0).re)
    (hanti : AntitoneOn (fun t => (w t ^ 3).re) (Icc 0 1))
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, w t ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    w t = sqrt (w t ^ 2) := by
  rcases eq_or_ne (w t) 0 with ht₀ | ht₀
  · simp [ht₀]
  · exact (sqrt_eq_of_sq_eq_of_re_pos rfl (re_pos_of_antitone_re_cube hw h₀ hanti hne ht ht₀)).symm

/-- A continuous square-root branch of an even monomial times nonvanishing analytic data
has an analytic nonvanishing unit factor on the whole disc. The rotated slit fixes its sign;
no analyticity hypothesis on the supplied branch is needed. -/
theorem exists_analyticOnNhd_factor_of_sq_mul_eq_sub_pow
    {F h : ℂ → ℂ} {z₀ ρ : ℂ} {r : ℝ} (hr : 0 < r) (hρ : ρ ≠ 0) (k : ℕ)
    (hF : AnalyticOnNhd ℂ F (ball z₀ r)) (hFne : ∀ z ∈ ball z₀ r, F z ≠ 0)
    (hh : ContinuousOn h {z | z ∈ ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane})
    (hroot : ∀ z ∈ ball z₀ r, (z - z₀) / ρ ∈ slitPlane →
      h z ^ 2 * F z = (z - z₀) ^ (2 * k)) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, S z ≠ 0 ∧ S z ^ 2 * F z = 1) ∧
      ∀ z ∈ ball z₀ r, (z - z₀) / ρ ∈ slitPlane → h z = (z - z₀) ^ k * S z := by
  let D := {z : ℂ | z ∈ ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane}
  have hDc : IsPathConnected D := isPathConnected_ball_inter_sub_div_slitPlane hr hρ
  obtain ⟨c, hc⟩ := hDc.nonempty
  have hD : IsPreconnected D := hDc.isConnected.isPreconnected
  -- TauCeti supplies a holomorphic square root on the simply connected disc.
  obtain ⟨T, hT, hTsq⟩ := TauCeti.exists_differentiableOn_pow_eq
    ((convex_ball z₀ r).isSimplyConnected ⟨z₀, mem_ball_self hr⟩) isOpen_ball
    hF.differentiableOn (by rintro ⟨z, hz, hzero⟩; exact hFne z hz hzero)
    (by norm_num : (2 : ℕ) ≠ 0)
  have hTsq' (z : ℂ) (hz : z ∈ ball z₀ r) : T z ^ 2 = F z := hTsq hz
  have hTa := hT.analyticOnNhd isOpen_ball
  have hTne (z : ℂ) (hz : z ∈ ball z₀ r) : T z ≠ 0 := by
    intro hzero
    have h := hTsq' z hz
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact hFne z hz h.symm
  let R := fun z => h z * T z / (z - z₀) ^ k
  have hzne (z : ℂ) (hz : z ∈ D) : z - z₀ ≠ 0 :=
    (div_ne_zero_iff.mp (slitPlane_ne_zero hz.2)).1
  have hRc : ContinuousOn R D := by
    exact (hh.mul (hTa.continuousOn.mono (fun _ hz => hz.1))).div
      (continuousOn_id.sub continuousOn_const |>.pow k) (fun z hz => pow_ne_zero _ (hzne z hz))
  have hRsq (z : ℂ) (hz : z ∈ D) : R z ^ 2 = 1 := by
    dsimp only [R]
    have h1 := hroot z hz.1 hz.2
    have h2 := hTsq' z hz.1
    rw [div_pow, mul_pow, h2, ← pow_mul, Nat.mul_comm k 2, h1]
    exact div_self (pow_ne_zero _ (hzne z hz))
  have hfin : (R '' D).Finite := ((finite_singleton (-1 : ℂ)).insert 1).subset (by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_insert_iff.mpr (sq_eq_one_iff.mp (hRsq z hz)))
  have hconst (z : ℂ) (hz : z ∈ D) : R z = R c := by
    by_contra hne
    have hnon : (R '' D).Nontrivial := ⟨R z, mem_image_of_mem R hz, R c, mem_image_of_mem R hc, hne⟩
    exact hfin.not_infinite ((hD.image R hRc).infinite_of_nontrivial hnon)
  let S := fun z => R c / T z
  have hSa : AnalyticOnNhd ℂ S (ball z₀ r) := fun z hz =>
    analyticAt_const.div (hTa z hz) (hTne z hz)
  have hRne : R c ≠ 0 := by
    intro hzero
    have h := hRsq c hc
    simp only [hzero, zero_pow two_ne_zero, zero_ne_one] at h
  refine ⟨S, hSa, fun z hz => ⟨div_ne_zero hRne (hTne z hz), ?_⟩, fun z hz hcut => ?_⟩
  · dsimp only [S]
    rw [div_pow, hRsq c hc, hTsq' z hz]
    field_simp [hFne z hz]
  · have h := hconst z ⟨hz, hcut⟩
    dsimp only [R] at h
    dsimp only [S]
    field_simp [hTne z hz, hzne z ⟨hz, hcut⟩] at h ⊢
    linear_combination h

end Complex

