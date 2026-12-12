/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG

import DLMF.Gamma.Integrals.BarnesAndRamanujan
import DLMF.Gamma.SectorExpansions
import DLMF.Gamma.VerticalStrips
import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Uniform bounds for Meijer G closing segments

The Gamma strip estimates control the horizontal segments of a vertical truncation. For
a rightmost closing line, reflection and fixed-shift Gamma ratios reduce the bound to
a nonnegative power of the reciprocal of real Gamma. The translated integer abscissae
keep the reflected sine factors uniformly separated from their zeros. Reflection of
the parameters and the integration variable gives the corresponding leftward bounds.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- The difference between the Gamma decay rate and the growth from the argument. -/
@[expose]
def MeijerGParameters.verticalGap (P : MeijerGParameters) (w : ℂ) : ℝ :=
  ((P.m : ℝ) + P.n - ((P.p : ℝ) + P.q) / 2) * π - |w.im|

/-- The endpoint absolute values bound absolute value throughout a closed interval. -/
private theorem abs_le_max_abs_of_mem_Icc {u v x : ℝ} (hx : x ∈ Icc u v) :
    |x| ≤ max |u| |v| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have H := (neg_le_abs u).trans (le_max_left |u| |v|)
    linarith [hx.1]
  · exact hx.2.trans ((le_abs_self v).trans (le_max_right _ _))

/-- An eventual bound along a restricted pullback holds above one uniform threshold. -/
private theorem eventually_comap_atTop_inf_principal_iff {α : Type*}
    (f : α → ℝ) (S : Set α) {p : α → Prop} :
    (∀ᶠ z in Filter.comap f atTop ⊓ 𝓟 S, p z) ↔
      ∃ T : ℝ, ∀ z : α, T ≤ f z → z ∈ S → p z := by
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun z hz => hT _ hz z rfl⟩
  · rintro ⟨T, hT⟩
    exact ⟨T, fun _ ht z hz => hT z (hz.symm ▸ ht)⟩

/-- The filter of large absolute heights in the closed vertical strip. -/
private def highVerticalStrip (u v : ℝ) : Filter ℂ :=
  Filter.comap (fun z : ℂ => |z.im|) atTop ⊓ 𝓟 {z | z.re ∈ Icc u v}

/-- Eventual properties on a vertical strip hold uniformly above a fixed absolute height. -/
private theorem eventually_highVerticalStrip_iff {u v : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in highVerticalStrip u v, p z) ↔
      ∃ T : ℝ, ∀ z : ℂ, T ≤ |z.im| → z.re ∈ Icc u v → p z :=
  eventually_comap_atTop_inf_principal_iff _ _

/-- Gamma and reciprocal Gamma have uniform polynomial-exponential bounds in a shifted vertical
strip. -/
private theorem exists_Gamma_add_signed_strip_bounds (a : ℂ) {u v d : ℝ} (hd : |d| = 1) :
    (∃ C > 0, ∃ K : ℕ, ∀ᶠ z in highVerticalStrip u v,
      ‖Gamma (a + (d : ℂ) * z)‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (-π * |z.im| / 2)) ∧
    (∃ C > 0, ∃ K : ℕ, ∀ᶠ z in highVerticalStrip u v,
      ‖(Gamma (a + (d : ℂ) * z))⁻¹‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (π * |z.im| / 2)) := by
  let X := |a.re| + max |u| |v|
  have hX (z : ℂ) (hz : z.re ∈ Icc u v) : a.re + d * z.re ∈ Icc (-X) X := by
    apply abs_le.mp
    calc
      _ ≤ |a.re| + |d * z.re| := abs_add_le _ _
      _ ≤ X := by
        rw [abs_mul, hd, one_mul]
        exact add_le_add_right (abs_le_max_abs_of_mem_Icc hz) _
  have he (z : ℂ) : a + (d : ℂ) * z =
      ((a.re + d * z.re : ℝ) : ℂ) + I * (a.im + d * z.im : ℝ) := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have hY (z : ℂ) : |d * z.im| = |z.im| := by rw [abs_mul, hd, one_mul]
  obtain ⟨A, hA, KA, hGA⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (-X) X
    |a.im| (abs_nonneg _)
  obtain ⟨B, hB, KB, hGB⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le_shifted_strip X
    |a.im| (abs_nonneg _)
  refine ⟨⟨A, hA, KA, eventually_highVerticalStrip_iff.mpr ⟨1 + |a.im|, ?_⟩⟩,
    ⟨B, hB, KB, eventually_highVerticalStrip_iff.mpr ⟨0, ?_⟩⟩⟩
  · intro z hy hz
    rw [he]
    simpa only [hY] using hGA _ (hX z hz) _ le_rfl (d * z.im) (by rwa [hY])
  · intro z _ hz
    rw [he]
    simpa only [hY] using hGB _ (hX z hz) _ le_rfl (d * z.im)

/-- The strip width controls the real-coordinate part of the exponential kernel bound. -/
private theorem norm_exp_mul_le_strip {u v : ℝ} {z : ℂ} (hz : z.re ∈ Icc u v) (w : ℂ) :
    ‖exp (z * w)‖ ≤ Real.exp (max |u| |v| * |w.re|) * Real.exp (|w.im| * |z.im|) := by
  rw [norm_exp, ← Real.exp_add, mul_re]
  apply Real.exp_le_exp.mpr
  have hR : z.re * w.re ≤ max |u| |v| * |w.re| := by
    calc
      _ ≤ |z.re * w.re| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; gcongr; exact abs_le_max_abs_of_mem_Icc hz
  have hI : -(z.im * w.im) ≤ |w.im| * |z.im| := by
    simpa only [abs_mul, mul_comm |w.im|] using neg_le_abs (z.im * w.im)
  linarith

/-- Uniform vertical decay for the Meijer G kernel with the real coordinate confined to a
bounded interval. The rates combine to the angular gap in DLMF §16.17(i). -/
theorem exists_meijerGKernelLog_vertical_strip_bound (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) (u v : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∃ T : ℝ, ∀ z : ℂ, T ≤ |z.im| → z.re ∈ Icc u v →
      ‖meijerGKernelLog P w z‖ ≤ C * (1 + |z.im|) ^ K *
        Real.exp (-(P.verticalGap w * |z.im|)) := by
  let l := highVerticalStrip u v
  let X (z : ℂ) := 1 + |z.im|
  let N (z : ℂ) := Real.exp (-π * |z.im| / 2)
  let D (z : ℂ) := Real.exp (π * |z.im| / 2)
  have hX : ∀ᶠ z in l, 0 ≤ X z := Eventually.of_forall fun _ => by dsimp [X]; positivity
  have hN : ∀ᶠ z in l, 0 ≤ N z := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hD : ∀ᶠ z in l, 0 ≤ D z := Eventually.of_forall fun _ => (Real.exp_pos _).le
  obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_meijer_list_norm_bound_filter (P.b.take P.m)
    (fun b z => Gamma (b - z)) X N hX hN fun b _ => by
      simpa only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg, X, N] using
        (exists_Gamma_add_signed_strip_bounds b (u := u) (v := v) (d := -1) (by norm_num)).1
  obtain ⟨C₂, hC₂, K₂, h₂⟩ := exists_meijer_list_norm_bound_filter (P.a.take P.n)
    (fun a z => Gamma (1 - a + z)) X N hX hN fun a _ => by
      simpa only [ofReal_one, one_mul, X, N] using
        (exists_Gamma_add_signed_strip_bounds (1 - a) (u := u) (v := v) (d := 1) (by norm_num)).1
  obtain ⟨C₃, hC₃, K₃, h₃⟩ := exists_meijer_list_norm_bound_filter (P.b.drop P.m)
    (fun b z => (Gamma (1 - b + z))⁻¹) X D hX hD fun b _ => by
      simpa only [ofReal_one, one_mul, X, D] using
        (exists_Gamma_add_signed_strip_bounds (1 - b) (u := u) (v := v) (d := 1) (by norm_num)).2
  obtain ⟨C₄, hC₄, K₄, h₄⟩ := exists_meijer_list_norm_bound_filter (P.a.drop P.n)
    (fun a z => (Gamma (a - z))⁻¹) X D hX hD fun a _ => by
      simpa only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg, X, D] using
        (exists_Gamma_add_signed_strip_bounds a (u := u) (v := v) (d := -1) (by norm_num)).2
  let W := Real.exp (max |u| |v| * |w.re|)
  have hstrip : ∀ᶠ z in l, z.re ∈ Icc u v :=
    eventually_highVerticalStrip_iff.mpr ⟨0, fun _ _ hz => hz⟩
  refine ⟨C₁ * C₂ * C₃ * C₄ * W, by dsimp only [W]; positivity, K₁ + K₂ + K₃ + K₄,
    eventually_highVerticalStrip_iff.mp ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, hstrip] with z hz₁ hz₂ hz₃ hz₄ hz
  have he :
      N z ^ (P.b.take P.m).length * N z ^ (P.a.take P.n).length *
        D z ^ (P.b.drop P.m).length * D z ^ (P.a.drop P.n).length *
        Real.exp (|w.im| * |z.im|) =
        Real.exp (-(P.verticalGap w * |z.im|)) := by
    simp only [N, D, ← Real.exp_nat_mul, ← Real.exp_add, List.length_take,
      List.length_drop, MeijerGParameters.verticalGap, MeijerGParameters.q, MeijerGParameters.p]
    have hm : P.m ≤ P.b.length := hP.1
    have hn : P.n ≤ P.a.length := hP.2.1
    rw [min_eq_left hm, min_eq_left hn, Nat.cast_sub hm, Nat.cast_sub hn]
    congr 1
    ring
  calc
    _ ≤ (C₁ * X z ^ K₁ * N z ^ (P.b.take P.m).length) *
        (C₂ * X z ^ K₂ * N z ^ (P.a.take P.n).length) *
        (C₃ * X z ^ K₃ * D z ^ (P.b.drop P.m).length) *
        (C₄ * X z ^ K₄ * D z ^ (P.a.drop P.n).length) *
        (W * Real.exp (|w.im| * |z.im|)) := by
      unfold meijerGKernelLog
      simp only [norm_mul]
      have hW := norm_exp_mul_le_strip hz w
      gcongr
    _ = _ := by
      simp only [pow_add, ← he, ← show X z = 1 + |z.im| from rfl]
      ring

/-- The filter of vertical lines with abscissas tending right in a shifted integer progression. -/
private def rightLines (ρ : ℝ) : Filter ℂ :=
  Filter.comap Complex.re atTop ⊓ 𝓟 {z | ∃ n : ℕ, z.re = (n : ℝ) + ρ}

/-- An eventual property of right lines holds uniformly beyond an abscissa threshold. -/
private theorem eventually_rightLines_iff {ρ : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in rightLines ρ, p z) ↔
      ∃ T : ℝ, ∀ z : ℂ, T ≤ z.re → (∃ n : ℕ, z.re = (n : ℝ) + ρ) → p z :=
  eventually_comap_atTop_inf_principal_iff _ _

/-- Real parts on the translated lines eventually exceed every fixed bound. -/
private theorem eventually_rightLines_re_ge (ρ T : ℝ) : ∀ᶠ z in rightLines ρ, T ≤ z.re :=
  eventually_rightLines_iff.mpr ⟨T, fun _ hz _ => hz⟩

/-- The ratio of two shifted Gamma factors grows at most polynomially towards the right. -/
private theorem eventually_norm_Gamma_ratio_of_tendsto_re {l : Filter ℂ}
    (hre : Tendsto re l atTop) (a b : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖Gamma (z + a) / Gamma (z + b)‖ ≤ C * (1 + ‖z‖) ^ K := by
  obtain ⟨C, R, hC, hR, h⟩ := DLMF.Gamma.exists_norm_Gamma_ratio_rightHalfPlane_le a b
  obtain ⟨K, hK⟩ := exists_nat_ge (a - b).re
  refine ⟨C, hC, K, (hre.eventually (eventually_ge_atTop R)).mono fun z hz => ?_⟩
  have hn : R ≤ ‖z‖ := hz.trans (re_le_norm _)
  have h₀ : 0 ≤ z.re := (zero_le_one.trans hR).trans hz
  calc
    _ ≤ C * ‖z‖ ^ (a - b).re := h z h₀ hn
    _ ≤ C * ‖z‖ ^ K := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hR.trans hn) hK) hC.le
    _ ≤ C * (1 + ‖z‖) ^ K := by gcongr; linarith

/-- A fixed shift of Gamma incurs at most polynomial growth relative to unshifted Gamma. -/
private theorem eventually_norm_Gamma_add_of_tendsto_re {l : Filter ℂ}
    (hre : Tendsto re l atTop) (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖Gamma (z + a)‖ ≤ C * (1 + ‖z‖) ^ K * ‖Gamma z‖ := by
  obtain ⟨C, hC, K, h⟩ := eventually_norm_Gamma_ratio_of_tendsto_re hre a 0
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [h, hre.eventually (eventually_ge_atTop 1)] with z hz h₁
  have hΓ := Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le h₁)
  have H := mul_le_mul_of_nonneg_right hz (norm_nonneg (Gamma z))
  rw [add_zero, ← norm_mul, div_mul_cancel₀ _ hΓ] at H
  exact H

/-- A fixed shift of reciprocal Gamma incurs at most polynomial relative growth. -/
private theorem eventually_norm_inv_Gamma_add_of_tendsto_re {l : Filter ℂ}
    (hre : Tendsto re l atTop) (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖(Gamma (z + a))⁻¹‖ ≤ C * (1 + ‖z‖) ^ K * ‖(Gamma z)⁻¹‖ := by
  obtain ⟨C, hC, K, h⟩ := eventually_norm_Gamma_ratio_of_tendsto_re hre 0 a
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [h, hre.eventually (eventually_ge_atTop 1)] with z hz h₁
  have hΓ := Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le h₁)
  have H := mul_le_mul_of_nonneg_right hz (norm_nonneg (Gamma z)⁻¹)
  rw [add_zero, ← norm_mul,
    show Gamma z / Gamma (z + a) * (Gamma z)⁻¹ = (Gamma (z + a))⁻¹ by
      rw [div_eq_mul_inv, mul_comm (Gamma z), mul_assoc, mul_inv_cancel₀ hΓ, mul_one]] at H
  exact H

/-- Reflection gives a reciprocal Gamma bound with exponential decay in height. -/
private theorem eventually_norm_reflected_Gamma_of_tendsto_re {l : Filter ℂ}
    (hre : Tendsto re l atTop) {a : ℂ}
    (hs : ∃ A > 0, ∀ᶠ z in l,
      A * Real.exp (π * |z.im|) ≤ ‖sin ((π : ℂ) * (a - z))‖) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖Gamma (a - z)‖ ≤ C * (1 + ‖z‖) ^ K *
        (‖(Gamma z)⁻¹‖ * Real.exp (-π * |z.im|)) := by
  obtain ⟨C, hC, K, h⟩ := eventually_norm_inv_Gamma_add_of_tendsto_re hre (1 - a)
  obtain ⟨A, hA, hSine⟩ := hs
  refine ⟨(π / A) * C, by positivity, K, ?_⟩
  filter_upwards [h, hSine, hre.eventually (eventually_ge_atTop a.re)] with z hz hs hp
  have hg : Gamma (1 - (a - z)) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [sub_re, one_re]
    linarith)
  have H := (eq_mul_inv_iff_mul_eq₀ hg).mpr (Gamma_mul_Gamma_one_sub (a - z))
  rw [H, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le,
    show 1 - (a - z) = z + (1 - a) by ring]
  calc
    _ ≤ (π / (A * Real.exp (π * |z.im|))) * (C * (1 + ‖z‖) ^ K * ‖(Gamma z)⁻¹‖) :=
      mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hA (Real.exp_pos _)) hs) hz
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_inv]; ring

/-- Reflected reciprocal Gamma is bounded by Gamma times polynomial and exponential growth
factors. -/
private theorem eventually_norm_reflected_inv_Gamma_of_tendsto_re {l : Filter ℂ}
    (hre : Tendsto re l atTop) (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖(Gamma (a - z))⁻¹‖ ≤ C * (1 + ‖z‖) ^ K *
        (‖Gamma z‖ * Real.exp (π * |z.im|)) := by
  obtain ⟨C, hC, K, h⟩ := eventually_norm_Gamma_add_of_tendsto_re hre (1 - a)
  let A := Real.exp (π * |a.im|) / π
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨C * A, mul_pos hC hA, K, ?_⟩
  filter_upwards [h, hre.eventually (eventually_ge_atTop a.re)] with z hz hp
  have hp' : (a - z).re < 1 := by simp only [sub_re]; linarith
  have hΓ := DLMF.Gamma.RamanujanIntegral.norm_recip_Gamma_le_reflect hp'
  have hexp : Real.exp (π * |(a - z).im|) ≤ Real.exp (π * |a.im|) * Real.exp (π * |z.im|) := by
    rw [← Real.exp_add, sub_im]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_sub a.im z.im, Real.pi_pos])
  calc
    _ ≤ ‖Gamma (z + (1 - a))‖ * (Real.exp (π * |a.im|) * Real.exp (π * |z.im|)) / π := by
      rw [show z + (1 - a) = 1 - (a - z) by ring]
      exact hΓ.trans (by gcongr)
    _ ≤ (C * (1 + ‖z‖) ^ K * ‖Gamma z‖) *
         (Real.exp (π * |a.im|) * Real.exp (π * |z.im|)) / π := by gcongr
    _ = _ := by dsimp only [A]; ring

/-- Horizontal separation from the zeros gives an exponential lower bound for the sine. -/
private theorem abs_sin_pi_sub_mul_exp_le (a z : ℂ) {ρ : ℝ} {n : ℕ}
    (hz : z.re = (n : ℝ) + ρ) :
    (|Real.sin (π * (a.re - ρ))| / 2 * Real.exp (-π * |a.im|)) *
      Real.exp (π * |z.im|) ≤ ‖sin ((π : ℂ) * (a - z))‖ := by
  have he : |Real.sin (π * (a.re - z.re))| = |Real.sin (π * (a.re - ρ))| := by
    rw [hz, show π * (a.re - ((n : ℝ) + ρ)) = π * (a.re - ρ) - n * π by ring,
      Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hw : a - z = ((a.re - z.re : ℝ) : ℂ) + ((a.im - z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hl := BarnesResidue.abs_sin_mul_exp_le_norm_sin (a.re - z.re) (a.im - z.im)
  rw [he, ← hw] at hl
  have ht : |z.im| ≤ |a.im| + |a.im - z.im| := by
    simpa only [abs_sub_comm a.im z.im] using
      (calc |z.im| = |(z.im - a.im) + a.im| := by congr 1; ring
            _ ≤ |z.im - a.im| + |a.im| := abs_add_le _ _
            _ = |a.im| + |z.im - a.im| := add_comm _ _)
  refine le_trans ?_ hl
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  linarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)]

/-- Reciprocal Gamma on a vertical line is bounded by the reciprocal at its real
coordinate, times the vertical exponential factor. -/
theorem norm_inv_Gamma_le_real_mul_exp {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖(Gamma z)⁻¹‖ ≤ (Real.Gamma z.re)⁻¹ * Real.exp (π * |z.im| / 2) := by
  have hR : 0 < Real.Gamma z.re := Real.Gamma_pos_of_pos (by linarith)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hR.le) (Real.exp_pos _).le)).mp
  have h := DLMF.Gamma.norm_recip_Gamma_sq_le hz z.im
  rw [mul_comm I, Complex.re_add_im] at h
  refine h.trans_eq ?_
  rw [mul_pow, inv_pow, ← Real.exp_nat_mul]
  norm_num
  ring

/-- A rightward family of points with uniformly separated reflected sine factors satisfies the
polynomial-exponential kernel bound. The factor involving real Gamma is retained for `p < q`. -/
theorem eventually_meijerGKernelLog_right_bound_of_tendsto (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) {l : Filter ℂ} (hre : Tendsto re l atTop)
    (hs : ∀ b ∈ P.b.take P.m, ∃ A > 0, ∀ᶠ z in l,
      A * Real.exp (π * |z.im|) ≤ ‖sin ((π : ℂ) * (b - z))‖)
    (hpq : P.p ≤ P.q) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in l,
      ‖meijerGKernelLog P w z‖ ≤
        (C * (1 + z.re) ^ K * (Real.Gamma z.re)⁻¹ ^ (P.q - P.p) *
          Real.exp (w.re * z.re)) *
        ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by
  let X (z : ℂ) := 1 + ‖z‖
  let G (z : ℂ) := ‖Gamma z‖
  let H (z : ℂ) := ‖(Gamma z)⁻¹‖
  let S (z : ℂ) := Real.exp (π * |z.im|)
  let R (z : ℂ) := Real.exp (-π * |z.im|)
  have hX : ∀ᶠ z in l, 0 ≤ X z := Eventually.of_forall fun _ => by
    dsimp only [X]; positivity
  have hG : ∀ᶠ z in l, 0 ≤ G z := Eventually.of_forall fun _ => norm_nonneg _
  have hH : ∀ᶠ z in l, 0 ≤ H z := Eventually.of_forall fun _ => norm_nonneg _
  have hS : ∀ᶠ z in l, 0 ≤ S z := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hR : ∀ᶠ z in l, 0 ≤ R z := Eventually.of_forall fun _ => (Real.exp_pos _).le
  obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_meijer_list_norm_bound_filter (P.b.take P.m)
    (fun b z => Gamma (b - z)) X (fun z => H z * R z) hX
    (hH.mp (hR.mono fun _ hr hh => mul_nonneg hh hr)) fun b hb => by
      exact eventually_norm_reflected_Gamma_of_tendsto_re hre (hs b hb)
  obtain ⟨C₂, hC₂, K₂, h₂⟩ := exists_meijer_list_norm_bound_filter (P.a.take P.n)
    (fun a z => Gamma (1 - a + z)) X G hX hG fun a _ => by
      simpa only [add_comm (1 - a)] using eventually_norm_Gamma_add_of_tendsto_re hre (1 - a)
  obtain ⟨C₃, hC₃, K₃, h₃⟩ := exists_meijer_list_norm_bound_filter (P.b.drop P.m)
    (fun b z => (Gamma (1 - b + z))⁻¹) X H hX hH fun b _ => by
      simpa only [add_comm (1 - b)] using eventually_norm_inv_Gamma_add_of_tendsto_re hre (1 - b)
  obtain ⟨C₄, hC₄, K₄, h₄⟩ := exists_meijer_list_norm_bound_filter (P.a.drop P.n)
    (fun a z => (Gamma (a - z))⁻¹) X (fun z => G z * S z) hX
    (hG.mp (hS.mono fun _ hs hg => mul_nonneg hg hs)) fun a _ => by
      exact eventually_norm_reflected_inv_Gamma_of_tendsto_re hre a
  let C := C₁ * C₂ * C₃ * C₄
  let K := K₁ + K₂ + K₃ + K₄
  refine ⟨C, by dsimp only [C]; positivity, K, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, hre.eventually (eventually_ge_atTop 1)]
    with z hz₁ hz₂ hz₃ hz₄ hz
  have hA : (P.a.take P.n).length + (P.a.drop P.n).length = P.p := by
    rw [← List.length_append, List.take_append_drop]
    rfl
  have hB : (P.b.take P.m).length + (P.b.drop P.m).length = P.q := by
    rw [← List.length_append, List.take_append_drop]
    rfl
  have hnormExp : ‖exp (z * w)‖ ≤ Real.exp (w.re * z.re) * Real.exp (|w.im| * |z.im|) := by
    rw [norm_exp, ← Real.exp_add, mul_re]
    apply Real.exp_le_exp.mpr
    have him : -(z.im * w.im) ≤ |w.im| * |z.im| := by
      simpa only [abs_mul, mul_comm |w.im|] using neg_le_abs (z.im * w.im)
    rw [mul_comm w.re]
    linarith
  have hpoly : X z ^ K ≤ (1 + z.re) ^ K * (1 + |z.im|) ^ K := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by dsimp only [X]; positivity)
    have hRe : 0 ≤ z.re := zero_le_one.trans hz
    have h := norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hRe] at h
    dsimp only [X]
    nlinarith [mul_nonneg hRe (abs_nonneg z.im)]
  have hcancel : G z ^ P.p * H z ^ P.q = H z ^ (P.q - P.p) := by
    have hcz : G z * H z = 1 := by
      dsimp only [G, H]
      rw [← norm_mul, mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hz)), norm_one]
    conv_lhs => rw [show P.q = P.p + (P.q - P.p) by omega]
    rw [pow_add, ← mul_assoc, ← mul_pow, hcz, one_pow, one_mul]
  let V := Real.exp (π * |z.im| / 2)
  have hRecip : H z ≤ (Real.Gamma z.re)⁻¹ * V :=
    norm_inv_Gamma_le_real_mul_exp (by linarith)
  have hExp :
      R z ^ (P.b.take P.m).length * S z ^ (P.a.drop P.n).length *
        V ^ (P.q - P.p) * Real.exp (|w.im| * |z.im|) =
        Real.exp (-(P.verticalGap w * |z.im|)) := by
    have hm : P.m ≤ P.b.length := hP.1
    have hn : P.n ≤ P.a.length := hP.2.1
    have hqp : P.a.length ≤ P.b.length := hpq
    simp only [R, S, V, ← Real.exp_nat_mul, ← Real.exp_add, List.length_take,
      List.length_drop, MeijerGParameters.verticalGap, MeijerGParameters.p, MeijerGParameters.q]
    rw [min_eq_left hm, Nat.cast_sub hn, Nat.cast_sub hqp]
    congr 1
    ring
  calc
    _ ≤ (C₁ * X z ^ K₁ * (H z * R z) ^ (P.b.take P.m).length) *
        (C₂ * X z ^ K₂ * G z ^ (P.a.take P.n).length) *
        (C₃ * X z ^ K₃ * H z ^ (P.b.drop P.m).length) *
        (C₄ * X z ^ K₄ * (G z * S z) ^ (P.a.drop P.n).length) *
        (Real.exp (w.re * z.re) * Real.exp (|w.im| * |z.im|)) := by
      unfold meijerGKernelLog
      simp only [norm_mul]
      gcongr
    _ = C * X z ^ K * (G z ^ P.p * H z ^ P.q) *
        (R z ^ (P.b.take P.m).length * S z ^ (P.a.drop P.n).length) *
        (Real.exp (w.re * z.re) * Real.exp (|w.im| * |z.im|)) := by
      rw [← hA, ← hB]
      simp only [C, K, mul_pow, pow_add]
      ring
    _ ≤ C * ((1 + z.re) ^ K * (1 + |z.im|) ^ K) *
        (((Real.Gamma z.re)⁻¹ * V) ^ (P.q - P.p)) *
        (R z ^ (P.b.take P.m).length * S z ^ (P.a.drop P.n).length) *
        (Real.exp (w.re * z.re) * Real.exp (|w.im| * |z.im|)) := by
      rw [hcancel]
      dsimp only [G, H, R, S, V, C] at *
      gcongr
    _ = _ := by rw [mul_pow, ← hExp]; ring

/-- The Meijer kernel on distant right lines has height decay governed by the vertical gap. -/
private theorem eventually_meijerGKernelLog_right_bound (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) {ρ : ℝ} (hρ : ∀ b ∈ P.b.take P.m, Real.sin (π * (b.re - ρ)) ≠ 0)
    (hpq : P.p ≤ P.q) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ z in rightLines ρ,
      ‖meijerGKernelLog P w z‖ ≤
        (C * (1 + z.re) ^ K * (Real.Gamma z.re)⁻¹ ^ (P.q - P.p) *
          Real.exp (w.re * z.re)) *
        ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by
  have hre : Tendsto re (rightLines ρ) atTop :=
    tendsto_atTop.mpr (eventually_rightLines_re_ge ρ)
  refine eventually_meijerGKernelLog_right_bound_of_tendsto P hP w hre (fun b hb => ?_) hpq
  let A := |Real.sin (π * (b.re - ρ))| / 2 * Real.exp (-π * |b.im|)
  have hA : 0 < A := mul_pos (half_pos (abs_pos.mpr (hρ b hb))) (Real.exp_pos _)
  have hR : ∀ᶠ z in rightLines ρ, ∃ n : ℕ, z.re = (n : ℝ) + ρ :=
    eventually_rightLines_iff.mpr ⟨0, fun _ _ h => h⟩
  refine ⟨A, hA, hR.mono fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := hz
  exact abs_sin_pi_sub_mul_exp_le b z hn

/-- On translated integer closing lines, the Meijer G kernel decays exponentially to the
right in the right-loop region, with the angular gap retained in the imaginary direction. -/
theorem exists_meijerGKernelLog_right_line_bound (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) {ρ : ℝ} (hρ : ∀ b ∈ P.b.take P.m, Real.sin (π * (b.re - ρ)) ≠ 0)
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    ∃ C > 0, ∃ K : ℕ, ∃ ε > 0, ∃ T : ℝ, ∀ z : ℂ, T ≤ z.re →
      (∃ n : ℕ, z.re = (n : ℝ) + ρ) →
      ‖meijerGKernelLog P w z‖ ≤ (C * (1 + z.re) ^ K * Real.exp (-ε * z.re)) *
        ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by
  obtain ⟨C, hC, K, hb⟩ := eventually_meijerGKernelLog_right_bound P hP w hρ
    (hw.elim le_of_lt (fun h => h.1.le))
  rcases hw with hpq | ⟨hpq, hw⟩
  · let D := |w.re| + 1
    obtain ⟨A, hA, hΓ⟩ := eventually_inv_real_Gamma_le_exp D (by dsimp only [D]; positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hΓ
    have hΓ' : ∀ᶠ z in rightLines ρ, 1 ≤ Real.Gamma z.re ∧
        (Real.Gamma z.re)⁻¹ ≤ A * Real.exp (-D * z.re) :=
      (eventually_rightLines_re_ge ρ T).mono fun _ hz => hT _ hz
    refine ⟨C * A, mul_pos hC hA, K, 1, one_pos, eventually_rightLines_iff.mp ?_⟩
    filter_upwards [hb, hΓ', eventually_rightLines_re_ge ρ 1] with z hz hg h₁
    have hn : 0 ≤ (Real.Gamma z.re)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hg.1)
    have hγ : (Real.Gamma z.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg.1
    have hp : (Real.Gamma z.re)⁻¹ ^ (P.q - P.p) ≤ (Real.Gamma z.re)⁻¹ := by
      rw [show P.q - P.p = (P.q - P.p - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_left hn (pow_le_one₀ hn hγ)
    have he : Real.exp (-D * z.re) * Real.exp (w.re * z.re) ≤ Real.exp (-1 * z.re) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self w.re)) (zero_le_one.trans h₁)]
    calc
      _ ≤ (C * (1 + z.re) ^ K * (A * Real.exp (-D * z.re)) * Real.exp (w.re * z.re)) *
          ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by
        exact hz.trans (by gcongr; exact hp.trans hg.2)
      _ = (C * A * (1 + z.re) ^ K * (Real.exp (-D * z.re) * Real.exp (w.re * z.re))) *
          ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by ring
      _ ≤ _ := by gcongr
  · refine ⟨C, hC, K, -w.re, neg_pos.mpr hw, eventually_rightLines_iff.mp ?_⟩
    filter_upwards [hb] with z hz
    simpa only [hpq, Nat.sub_self, pow_zero, mul_one, neg_neg] using hz

/-- Duality and negation of the logarithmic argument preserve the vertical gap. -/
private theorem verticalGap_dual_neg (P : MeijerGParameters) (w : ℂ) :
    P.dual.verticalGap (-w) = P.verticalGap w := by
  rw [MeijerGParameters.verticalGap, MeijerGParameters.verticalGap,
    MeijerGParameters.dual_p, MeijerGParameters.dual_q]
  simp only [MeijerGParameters.dual, neg_im, abs_neg]
  ring

/-- On translated integer closing lines in the left half-plane, the corresponding leftward
bound follows by interchanging the upper and lower Gamma blocks. -/
theorem exists_meijerGKernelLog_left_line_bound (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) {ρ : ℝ} (hρ : ∀ a ∈ P.a.take P.n, Real.sin (π * (1 - a.re - ρ)) ≠ 0)
    (hw : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re)) :
    ∃ C > 0, ∃ K : ℕ, ∃ ε > 0, ∃ T : ℝ, ∀ z : ℂ, T ≤ -z.re →
      (∃ n : ℕ, -z.re = (n : ℝ) + ρ) →
      ‖meijerGKernelLog P w z‖ ≤ (C * (1 - z.re) ^ K * Real.exp (-ε * (-z.re))) *
        ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := by
  have hw' : P.dual.p < P.dual.q ∨ (P.dual.p = P.dual.q ∧ (-w).re < 0) := by
    rcases hw with h | ⟨h, hw⟩
    · exact Or.inl (by simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using h)
    · exact Or.inr ⟨by simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using h.symm,
        by simpa only [neg_re, neg_neg] using neg_lt_zero.mpr hw⟩
  have hρ' (b : ℂ) (hb : b ∈ P.dual.b.take P.dual.m) : Real.sin (π * (b.re - ρ)) ≠ 0 := by
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simpa only [sub_re, one_re] using hρ a ha
  obtain ⟨C, hC, K, ε, hε, T, h⟩ := exists_meijerGKernelLog_right_line_bound P.dual hP.dual
    (-w) hρ' hw'
  refine ⟨C, hC, K, ε, hε, T, fun z hz hn => ?_⟩
  simpa only [meijerGKernelLog_dual_neg, neg_re, neg_im, abs_neg, ← sub_eq_add_neg,
    verticalGap_dual_neg] using h (-z) hz hn

end DLMF.Hypergeometric
