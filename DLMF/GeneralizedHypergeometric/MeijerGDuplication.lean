/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGContourClosure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Duplication of the Meijer G function

Legendre duplication applies to each Gamma factor after halving the contour.
The change of variable preserves the pole separation and the contour type.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric

open MeijerGContour

/-- Duplication of each ordered parameter, preserving both initial blocks. -/
@[expose]
def MeijerGParameters.double (P : MeijerGParameters) : MeijerGParameters :=
  ⟨P.a.flatMap (fun a => [a/2,a/2+1/2]),P.b.flatMap (fun b => [b/2,b/2+1/2]),2*P.m,2*P.n⟩

/-- Replace each parameter with its half and its half plus one half. -/
private abbrev doubledList (l : List ℂ) : List ℂ := l.flatMap (fun x => [x / 2, x / 2 + 1 / 2])

/-- Parameter duplication doubles the list length. -/
@[simp] private theorem length_doubledList (l : List ℂ) :
    (doubledList l).length = 2 * l.length := by
  simp [doubledList, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

/-- Initial blocks commute with parameter duplication. -/
private theorem take_doubledList (l : List ℂ) (n : ℕ) :
    (doubledList l).take (2 * n) = doubledList (l.take n) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons x l =>
      simp only [doubledList, List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_succ,
        List.take_succ_cons]
      rw [ih]

/-- Dropping doubled blocks commutes with parameter duplication. -/
private theorem drop_doubledList (l : List ℂ) (n : ℕ) :
    (doubledList l).drop (2 * n) = doubledList (l.drop n) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons x l =>
      simp only [doubledList, List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_succ,
        List.drop_succ_cons]
      exact ih l

/-- Locate the lower poles after duplication. -/
private theorem doubled_lower_pole {P : MeijerGParameters} {y : ℂ}
    (hy : y ∈ P.double.b.take P.double.m) (n : ℕ) :
    ∃ b ∈ P.b.take P.m, ∃ k : ℕ, y + (n : ℂ) = (b + k) / 2 := by
  change y ∈ (doubledList P.b).take (2 * P.m) at hy
  rw [take_doubledList] at hy
  obtain ⟨b, hb, H⟩ := List.mem_flatMap.mp hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl
  · exact ⟨b, hb, 2 * n, by push_cast; ring⟩
  · exact ⟨b, hb, 2 * n + 1, by push_cast; ring⟩

/-- Locate the upper poles after duplication. -/
private theorem doubled_upper_pole {P : MeijerGParameters} {y : ℂ}
    (hy : y ∈ P.double.a.take P.double.n) (n : ℕ) :
    ∃ a ∈ P.a.take P.n, ∃ k : ℕ, y - 1 - (n : ℂ) = (a - 1 - k) / 2 := by
  change y ∈ (doubledList P.a).take (2 * P.n) at hy
  rw [take_doubledList] at hy
  obtain ⟨a, ha, H⟩ := List.mem_flatMap.mp hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl
  · exact ⟨a, ha, 2 * n + 1, by push_cast; ring⟩
  · exact ⟨a, ha, 2 * n, by push_cast; ring⟩

/-- Contour scaled by one half with doubled parameter speed. -/
private def halfContour (L : MeijerGContour) : MeijerGContour where
  kind := L.kind
  path t := L.path (2 * t) / 2
  smooth := (L.smooth.comp (contDiff_const.mul contDiff_id)).div_const _

/-- Geometric conditions for the scaled contour. -/
private theorem geometry_halfContour {L : MeijerGContour} (hL : L.Geometry) :
    (halfContour L).Geometry := by
  obtain ⟨U, hU, u, v, hg⟩ := hL
  refine ⟨U / 2, half_pos hU, u / 2, v / 2, ?_⟩
  cases hk : L.kind <;> simp only [halfContour, hk] at hg ⊢
  all_goals
    constructor
    · intro t ht
      rw [hg.1 (2 * t) (by linarith)]
      push_cast
      ring
    · intro t ht
      rw [hg.2 (2 * t) (by linarith)]
      push_cast
      ring

/-- Derivative of the scaled contour. -/
private theorem deriv_halfContour (L : MeijerGContour) (t : ℝ) :
    deriv (halfContour L).path t = deriv L.path (2 * t) := by
  have hL : HasDerivAt L.path (deriv L.path (2 * t)) (2 * t) :=
    (L.smooth.differentiable (by simp) _).hasDerivAt
  have ht : HasDerivAt (fun v : ℝ => 2 * v) 2 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul 2
  have H : HasDerivAt (fun v : ℝ => L.path (2 * v) / 2) ((2 : ℝ) • deriv L.path (2 * t) / 2) t := by
    simpa only [Function.comp_def] using (hL.scomp t ht).div_const (2 : ℂ)
  change deriv (fun v : ℝ => L.path (2 * v) / 2) t = _
  rw [H.deriv, real_smul]
  push_cast
  ring

/-- Pointwise scaling identity for contour points. -/
private theorem point_half (r : ℝ) (z : ℂ) : point r (z / 2).im = point (2 * r) z.im / 2 := by
  rw [show z / (2 : ℂ) = z * (1 / 2) by ring]
  apply Complex.ext
  · rw [point_re, show point (2 * r) z.im / (2 : ℂ) = point (2 * r) z.im * (1 / 2) by ring]
    norm_num [Complex.mul_re, Complex.div_re]
    ring
  · rw [point_im, show point (2 * r) z.im / (2 : ℂ) = point (2 * r) z.im * (1 / 2) by ring]
    norm_num [Complex.mul_im, Complex.div_re, Complex.div_im]

/-- Rescale the straight segment integral. -/
private theorem segmentIntegral_half (u v q : ℂ) :
    DLMF.Core.segmentIntegral (fun z => (z - q / 2)⁻¹) (u / 2) (v / 2) =
      DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) u v := by
  simp only [DLMF.Core.segmentIntegral_def]
  have he (t : ℝ) : u / 2 + (t : ℂ) * (v / 2 - u / 2) - q / 2 =
      (u + (t : ℂ) * (v - u) - q) / 2 := by ring
  simp only [he, inv_div]
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  ring

/-- Rescale the return path integral. -/
private theorem returnIntegral_half (u v q : ℂ) (r : ℝ) :
    returnIntegral (fun z => (z - q / 2)⁻¹) (u / 2) (v / 2) r =
      returnIntegral (fun z => (z - q)⁻¹) u v (2 * r) := by
  rw [returnIntegral, point_half, point_half, segmentIntegral_half, segmentIntegral_half,
    segmentIntegral_half]
  rfl

/-- Winding number under positive dilation by one half. -/
private theorem winding_halfContour (L : MeijerGContour) (q : ℂ) (R : ℝ) :
    (halfContour L).winding (q / 2) R = L.winding q (2 * R) := by
  let L' := halfContour L
  let F (t : ℝ) := deriv L.path t * (L.path t - q)⁻¹
  have hpath (t : ℝ) : L'.path t = L.path (2 * t) / 2 := rfl
  have hout (t : ℝ) : deriv L'.path t * (L'.path t - q / 2)⁻¹ = (2 : ℂ) * F (2 * t) := by
    have he : L.path (2 * t) / 2 - q / 2 = (L.path (2 * t) - q) / 2 := by ring
    rw [deriv_halfContour, hpath, he, inv_div]
    dsimp only [F]
    ring
  have hI : (∫ t in -R..R, deriv L'.path t * (L'.path t - q / 2)⁻¹) =
      ∫ t in -(2 * R)..(2 * R), F t := by
    simp only [hout, intervalIntegral.integral_const_mul]
    have H := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := -R) (b := R) (2 : ℝ)
    simpa only [real_smul, ofReal_ofNat, mul_neg] using H
  change L'.winding (q / 2) R = _
  by_cases hk : L.kind = .vertical
  · have hk' : L'.kind = .vertical := hk
    rw [winding_eq_vertical_integral hk', winding_eq_vertical_integral hk, hI, hpath, hpath,
      mul_neg, returnIntegral_half]
  · have hk' : L'.kind ≠ .vertical := hk
    rw [winding_eq_rightLoop_integral hk', winding_eq_rightLoop_integral hk, hI, hpath, hpath,
      mul_neg, segmentIntegral_half]

/-- Admissibility of the scaled contour for duplicated parameters. -/
private theorem admissible_halfContour {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hD : P.double.Valid) : (halfContour L).Admissible P.double := by
  have ht : Tendsto (fun R : ℝ => 2 * R) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨hD, geometry_halfContour hL.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro y hy n t h
    obtain ⟨b, hb, k, hk⟩ := doubled_lower_pole hy n
    change L.path (2 * t) / 2 = y + n at h
    exact hL.2.2.1.1 b hb k (2 * t) (by linear_combination 2 * (h.trans hk))
  · intro y hy n t h
    obtain ⟨a, ha, k, hk⟩ := doubled_upper_pole hy n
    change L.path (2 * t) / 2 = y - 1 - n at h
    exact hL.2.2.1.2 a ha k (2 * t) (by linear_combination 2 * (h.trans hk))
  · intro y hy n
    obtain ⟨b, hb, k, hk⟩ := doubled_lower_pole hy n
    simp only [hk, winding_halfContour]
    exact (hL.2.2.2.1 b hb k).comp ht
  · intro y hy n
    obtain ⟨a, ha, k, hk⟩ := doubled_upper_pole hy n
    simp only [hk, winding_halfContour]
    exact (hL.2.2.2.2 a ha k).comp ht

/-- Group products over duplicated lists into pairs. -/
private theorem prod_map_doubledList (L : List ℂ) (f : ℂ → ℂ) :
    ((doubledList L).map f).prod = (L.map fun x => f (x / 2) * f (x / 2 + 1 / 2)).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [doubledList, List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

/-- Express the positive square root of π as a complex power. -/
private theorem sqrt_pi_eq_cpow : ((√π : ℝ) : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-- Apply gamma duplication to a product of pairs. -/
private theorem prod_Gamma_pairs (L : List ℂ) (f : ℂ → ℂ) :
    (L.map fun x => Gamma (f x / 2) * Gamma (f x / 2 + 1 / 2)).prod =
      (L.map fun x => Gamma (f x)).prod * (2 : ℂ) ^ ((L.length : ℂ) - (L.map f).sum) *
        (π : ℂ) ^ ((L.length : ℂ) / 2) := by
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, List.sum_cons, ih]
    have h := Gamma_mul_Gamma_add_half (f x / 2)
    rw [show 2 * (f x / 2) = f x by ring, sqrt_pi_eq_cpow] at h
    rw [h, show (L.length : ℂ) + 1 - (f x + (L.map f).sum) =
      (1 - f x) + ((L.length : ℂ) - (L.map f).sum) by ring, cpow_add _ _ h₂,
      show ((L.length : ℂ) + 1) / 2 = 1 / 2 + (L.length : ℂ) / 2 by ring, cpow_add _ _ hπ]
    ring

/-- Simplify gamma products with subtracted arguments after duplication. -/
private theorem prod_Gamma_doubled_sub (L : List ℂ) (s : ℂ) :
    ((doubledList L).map fun x => Gamma (x - s / 2)).prod =
      (L.map fun x => Gamma (x - s)).prod *
        (2 : ℂ) ^ ((L.length : ℂ) - (L.map fun x => x - s).sum) *
          (π : ℂ) ^ ((L.length : ℂ) / 2) := by
  rw [prod_map_doubledList]
  have he (x : ℂ) : Gamma (x / 2 - s / 2) * Gamma (x / 2 + 1 / 2 - s / 2) =
      Gamma ((x - s) / 2) * Gamma ((x - s) / 2 + 1 / 2) := by
    congr 2 <;> ring
  simp only [he, prod_Gamma_pairs L (fun x => x - s)]

/-- Simplify reflected gamma products after duplication. -/
private theorem prod_Gamma_doubled_one_sub (L : List ℂ) (s : ℂ) :
    ((doubledList L).map fun x => Gamma (1 - x + s / 2)).prod =
      (L.map fun x => Gamma (1 - x + s)).prod *
        (2 : ℂ) ^ ((L.length : ℂ) - (L.map fun x => 1 - x + s).sum) *
          (π : ℂ) ^ ((L.length : ℂ) / 2) := by
  rw [prod_map_doubledList]
  have he (x : ℂ) : Gamma (1 - x / 2 + s / 2) * Gamma (1 - (x / 2 + 1 / 2) + s / 2) =
      Gamma ((1 - x + s) / 2) * Gamma ((1 - x + s) / 2 + 1 / 2) := by
    rw [mul_comm]
    congr 2 <;> ring
  simp only [he, prod_Gamma_pairs L (fun x => 1 - x + s)]

/-- Products of inverse factors are inverses of products. -/
private theorem prod_map_inv_eq_inv_prod_map (L : List ℂ) (f : ℂ → ℂ) :
    (L.map fun x => (f x)⁻¹).prod = ((L.map f).prod)⁻¹ := by
  rw [List.prod_inv, List.map_map]
  rfl

/-- Sum an affine function over a list. -/
private theorem sum_map_affine (L : List ℂ) (u v : ℂ) :
    (L.map fun a => u * a + v).sum = u * L.sum + (L.length : ℂ) * v := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]
    ring

/-- Logarithmic argument for the duplicated Meijer function. -/
private def duplicationArgument (P : MeijerGParameters) (w : ℂ) : ℂ :=
  2 * w + ((2 * P.p : ℂ) - 2 * P.q) * Real.log 2

/-- Exponent of two in the duplication factor. -/
private def duplicationExponent (P : MeijerGParameters) : ℂ :=
  (P.m : ℂ) + P.n - P.p + P.a.sum - P.b.sum

/-- Exponent of π in the duplication factor. -/
private def duplicationPiExponent (P : MeijerGParameters) : ℂ :=
  (P.m : ℂ) + P.n - ((P.p : ℂ) + P.q) / 2

/-- Constant multiplying the duplicated Meijer kernel. -/
private def duplicationKernelFactor (P : MeijerGParameters) : ℂ :=
  (2 : ℂ) ^ duplicationExponent P * (π : ℂ) ^ duplicationPiExponent P

/-- Cancel exponential factors introduced by duplication. -/
private theorem duplication_exp_cancel (P : MeijerGParameters) (w s : ℂ) :
    (2 : ℂ) ^ ((P.q - (P.p : ℂ)) * s) * exp (s / 2 * duplicationArgument P w) = exp (s * w) := by
  have hlog : log (2 : ℂ) = (Real.log 2 : ℂ) := (ofReal_log two_pos.le).symm
  rw [cpow_def_of_ne_zero (by norm_num), hlog, ← exp_add]
  congr 1
  unfold duplicationArgument
  ring

/-- Duplication formula for the logarithmic kernel at a halved coordinate. -/
private theorem meijerGKernelLog_double_half (P : MeijerGParameters) (hP : P.Valid) (w s : ℂ) :
    meijerGKernelLog P.double (duplicationArgument P w) (s / 2) =
      duplicationKernelFactor P * meijerGKernelLog P w s := by
  let B₁ := P.b.take P.m
  let A₁ := P.a.take P.n
  let B₂ := P.b.drop P.m
  let A₂ := P.a.drop P.n
  let H (L : List ℂ) := (L.length : ℂ) - (L.map fun x => x - s).sum
  let J (L : List ℂ) := (L.length : ℂ) - (L.map fun x => 1 - x + s).sum
  let F (L : List ℂ) := (L.map fun x => Gamma (x - s)).prod
  let G (L : List ℂ) := (L.map fun x => Gamma (1 - x + s)).prod
  let K := F B₁ * G A₁ * (G B₂)⁻¹ * (F A₂)⁻¹
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : (B₁.length : ℂ) = P.m := by
    simp [B₁, List.length_take, min_eq_left (show P.m ≤ P.b.length from hP.1)]
  have hn : (A₁.length : ℂ) = P.n := by
    simp [A₁, List.length_take, min_eq_left (show P.n ≤ P.a.length from hP.2.1)]
  have hb : (B₂.length : ℂ) = (P.q : ℂ) - P.m := by
    rw [show B₂.length = P.q - P.m from List.length_drop, Nat.cast_sub hP.1]
  have ha : (A₂.length : ℂ) = (P.p : ℂ) - P.n := by
    rw [show A₂.length = P.p - P.n from List.length_drop, Nat.cast_sub hP.2.1]
  have hsA : A₁.sum + A₂.sum = P.a.sum := by
    simp only [A₁, A₂, ← List.sum_append, List.take_append_drop]
  have hsB : B₁.sum + B₂.sum = P.b.sum := by
    simp only [B₁, B₂, ← List.sum_append, List.take_append_drop]
  have eH (L : List ℂ) : H L = (L.length : ℂ) - L.sum + (L.length : ℂ) * s := by
    dsimp only [H]
    rw [show (L.map fun x => x - s).sum = 1 * L.sum + (L.length : ℂ) * (-s) by
      simpa only [one_mul, sub_eq_add_neg] using sum_map_affine L 1 (-s)]
    ring
  have eJ (L : List ℂ) : J L = L.sum - (L.length : ℂ) * s := by
    dsimp only [J]
    have he : (fun x : ℂ => 1 - x + s) = fun x => (-1) * x + (1 + s) :=
      funext fun _ => by ring
    rw [he, sum_map_affine]
    ring
  have hE : H B₁ + J A₁ - J B₂ - H A₂ = duplicationExponent P + ((P.q : ℂ) - P.p) * s := by
    rw [eH, eH, eJ, eJ, hm, hn, hb, ha, duplicationExponent]
    linear_combination hsA - hsB
  have hPi : ((B₁.length : ℂ) / 2 + (A₁.length : ℂ) / 2 -
      (B₂.length : ℂ) / 2 - (A₂.length : ℂ) / 2) = duplicationPiExponent P := by
    rw [hm, hn, hb, ha, duplicationPiExponent]
    ring
  have hK : meijerGKernelLog P w s = K * exp (s * w) := by
    simp only [meijerGKernelLog, K, F, G, B₁, B₂, A₁, A₂, prod_map_inv_eq_inv_prod_map]
  rw [hK]
  calc
    _ = K * ((2 : ℂ) ^ (H B₁ + J A₁ - J B₂ - H A₂) *
        (π : ℂ) ^ ((B₁.length : ℂ) / 2 + (A₁.length : ℂ) / 2 -
          (B₂.length : ℂ) / 2 - (A₂.length : ℂ) / 2)) *
          exp (s / 2 * duplicationArgument P w) := by
      simp only [meijerGKernelLog, MeijerGParameters.double, take_doubledList,
        drop_doubledList, prod_map_inv_eq_inv_prod_map]
      rw [prod_Gamma_doubled_sub, prod_Gamma_doubled_one_sub, prod_Gamma_doubled_one_sub,
        prod_Gamma_doubled_sub]
      simp only [K, H, J, F, G, B₁, A₁, B₂, A₂, sub_eq_add_neg, cpow_add _ _ h₂,
        cpow_add _ _ hπ, cpow_neg, mul_inv_rev, inv_inv]
      ring
    _ = _ := by
      rw [hE, hPi, cpow_add _ _ h₂, duplicationKernelFactor, ← duplication_exp_cancel P w s]
      ring

/-- Duplication doubles the upper parameter count. -/
@[simp] private theorem double_p (P : MeijerGParameters) : P.double.p = 2 * P.p :=
  length_doubledList P.a

/-- Duplication doubles the lower parameter count. -/
@[simp] private theorem double_q (P : MeijerGParameters) : P.double.q = 2 * P.q :=
  length_doubledList P.b

/-- The imaginary part of the logarithmic argument doubles. -/
private theorem duplicationArgument_im (P : MeijerGParameters) (w : ℂ) :
    (duplicationArgument P w).im = 2 * w.im := by
  have h : ((2 * P.p : ℂ) - 2 * P.q) * Real.log 2 =
      ((((2 * P.p : ℝ) - 2 * P.q) * Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [duplicationArgument, h, add_im, ofReal_im, add_zero]
  simp [Complex.mul_im]

/-- Real part of the transformed argument for equal parameter counts. -/
private theorem duplicationArgument_re_of_eq (P : MeijerGParameters) (w : ℂ) (h : P.p = P.q) :
    (duplicationArgument P w).re = 2 * w.re := by
  simp [duplicationArgument, h, Complex.mul_re]

/-- Transport the convergence region to the duplicated parameters. -/
private theorem meijerGContourRegion_double {P : MeijerGParameters} {kind : MeijerContourKind}
    {w : ℂ} (hw : MeijerGContourRegion P kind w) :
    MeijerGContourRegion P.double kind (duplicationArgument P w) := by
  have hm : P.double.m = 2 * P.m := rfl
  have hn : P.double.n = 2 * P.n := rfl
  cases kind
  · simp only [MeijerGContourRegion, double_p, double_q, hm, hn] at hw ⊢
    refine ⟨by omega, ?_⟩
    rw [duplicationArgument_im, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    push_cast
    nlinarith [hw.2]
  · simp only [MeijerGContourRegion, double_p, double_q] at hw ⊢
    rcases hw with h | ⟨h, hp, hw⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, by rw [duplicationArgument_re_of_eq P w h]; linarith⟩
  · simp only [MeijerGContourRegion, double_p, double_q] at hw ⊢
    rcases hw with h | ⟨h, hp, hw⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, by rw [duplicationArgument_re_of_eq P w h]; linarith⟩

/-- Cancel the kernel and contour scaling factors. -/
private theorem duplication_factor_cancel (P : MeijerGParameters) :
    ((2 : ℂ) ^ ((P.p : ℂ) + 1 + P.b.sum - P.m - P.n - P.a.sum) /
      (π : ℂ) ^ duplicationPiExponent P) * (duplicationKernelFactor P / 2) = 1 := by
  let E : ℂ := (P.p : ℂ) + 1 + P.b.sum - P.m - P.n - P.a.sum
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have hπ : (π : ℂ) ^ duplicationPiExponent P ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  change ((2 : ℂ) ^ E / (π : ℂ) ^ duplicationPiExponent P) * (duplicationKernelFactor P / 2) = 1
  have hE : E + duplicationExponent P = 1 := by
    dsimp only [E, duplicationExponent]
    ring
  calc
    _ = ((2 : ℂ) ^ E * (2 : ℂ) ^ duplicationExponent P) / 2 := by
      rw [duplicationKernelFactor]
      field_simp [hπ]
    _ = 1 := by rw [← cpow_add _ _ h₂, hE, cpow_one, div_self h₂]

/-- Duplication formula, DLMF 16.19.4: `G(z; a; b)` equals
`2^(p + 1 + Σb - m - n - Σa) π^(-(m + n - (p + q)/2))` times the Meijer G function with doubled
parameter lists at `2^(2p - 2q) z²`, in the logarithmic variable, wherever both integrals
converge. -/
@[dlmf 16.19.E4]
theorem meijerG_duplication {P : MeijerGParameters} {w : ℂ} (h : MeijerGConvergesLog P w)
    (hd : MeijerGConvergesLog P.double (2*w+((2*P.p:ℂ)-2*P.q)*Real.log 2)) :
    meijerGLog P w=
      (2:ℂ)^((P.p:ℂ)+1+P.b.sum-P.m-P.n-P.a.sum)/
      (π:ℂ)^((P.m:ℂ)+P.n-((P.p:ℂ)+P.q)/2)*
      meijerGLog P.double (2*w+((2*P.p:ℂ)-2*P.q)*Real.log 2) := by
  obtain ⟨L, hL, hw, _, hv⟩ := meijerGLog_has_value h
  have hdValid : P.double.Valid := by
    obtain ⟨_, _, hD, _, _, _⟩ := hd
    exact hD.1
  let M := halfContour L
  let u := duplicationArgument P w
  let C := duplicationKernelFactor P
  let f (t : ℝ) := deriv L.path t * meijerGKernelLog P w (L.path t)
  have hM : M.Admissible P.double := admissible_halfContour hL hdValid
  have hMw : MeijerGContourRegion P.double M.kind u := meijerGContourRegion_double hw
  have hValue : MeijerGHasValueLog P.double u ((2 * (π : ℂ) * I)⁻¹ *
      ∫ t : ℝ, deriv M.path t * meijerGKernelLog P.double u (M.path t)) :=
    ⟨M, hM, hMw, integrable_meijerG_contour hM hMw, rfl⟩
  have hI : (∫ t : ℝ, deriv M.path t * meijerGKernelLog P.double u (M.path t)) =
      (C / 2) * ∫ t : ℝ, f t := by
    have he (t : ℝ) : deriv M.path t * meijerGKernelLog P.double u (M.path t) = C * f (2 * t) := by
      rw [deriv_halfContour, show M.path t = L.path (2 * t) / 2 from rfl,
        meijerGKernelLog_double_half P hL.1]
      dsimp only [C, f]
      ring
    simp only [he, integral_const_mul, Measure.integral_comp_mul_left, real_smul]
    norm_num
    ring
  change meijerGLog P w = _ * meijerGLog P.double u
  rw [meijerGLog_eq_of_value hValue, hI, hv]
  have he := duplication_factor_cancel P
  dsimp only [C, duplicationPiExponent] at he ⊢
  linear_combination -((2 * (π : ℂ) * I)⁻¹ * ∫ t : ℝ, f t) * he

end DLMF.Hypergeometric
