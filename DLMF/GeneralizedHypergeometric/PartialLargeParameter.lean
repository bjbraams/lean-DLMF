/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.AsymptoticData
import DLMF.Gamma.SectorExpansions
import DLMF.GeneralizedHypergeometric.BarnesVerticalKernel
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Derivatives
import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Partial large-parameter shifts for the generalized hypergeometric function

Pairing the shifted upper and lower parameters gives uniform power-series bounds in the disk.
On the rest of the slit plane the same pairing gives polynomial bounds on the vertical Barnes
kernel, with at most linear growth in the shift from the unpaired lower parameter. Applying
Taylor's integral remainder after enough derivatives yields DLMF 16.11.10 to every order.
-/

public noncomputable section

open Complex Filter Set Finset Asymptotics MeasureTheory
open scoped Real Topology Interval

namespace DLMF.Hypergeometric

namespace PartialLargeParameter

/-- The vertical Barnes line through −1/2. -/
private def halfVertical (v : ℝ) : ℂ := -(1/2 : ℂ) + (v : ℂ) * I

/-- The line has constant real part −1/2. -/
@[simp] private theorem halfVertical_re (v : ℝ) : (halfVertical v).re = -1/2 := by
  norm_num [halfVertical, div_eq_mul_inv]

/-- The imaginary coordinate is the integration parameter. -/
@[simp] private theorem halfVertical_im (v : ℝ) : (halfVertical v).im = v := by
  simp [halfVertical]

/-- The upward tangent is i. -/
private theorem hasDerivAt_halfVertical (v : ℝ) : HasDerivAt halfVertical I v := by
  have hd : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
  unfold halfVertical
  simpa only [one_mul] using (hd.mul_const I).const_add (-(1/2 : ℂ))

/-- The parametrization covers the entire vertical line through −1/2. -/
private theorem range_halfVertical : range halfVertical = {s | s.re = -1/2} := by
  ext s
  constructor
  · rintro ⟨v, rfl⟩
    exact halfVertical_re v
  · intro hs
    refine ⟨s.im, ?_⟩
    exact Complex.ext ((halfVertical_re _).trans hs.symm) (halfVertical_im _)

/-- The line through −1/2 satisfies the Barnes contour conditions. -/
private theorem halfVertical_contour {a : Multiset ℂ} (ha : ∀ x ∈ a, 1/2 < x.re) :
    GeneralizedVerticalBarnesContour a halfVertical := by
  have hL : LipschitzWith 1 halfVertical := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm, halfVertical, NNReal.coe_one, one_mul]
    rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real]
  refine ⟨fun T _ => hL.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, ?_⟩
  · unfold GeneralizedBarnesSeparates SeparatesPoleSets
    rw [range_halfVertical]
    let ℓ : Set ℂ := Complex.re ⁻¹' Iio (-1/2)
    let u : Set ℂ := Complex.re ⁻¹' Ioi (-1/2)
    let S : Set ℂ := {s | s.re = -1/2}ᶜ
    have hl : Convex ℝ ℓ := (convex_Iio _).linear_preimage Complex.reCLM.toLinearMap
    have hu : Convex ℝ u := (convex_Ioi _).linear_preimage Complex.reCLM.toLinearMap
    have hℓS : ℓ ⊆ S := fun _ h => ne_of_lt h
    have huS : u ⊆ S := fun _ h => ne_of_gt h
    have hn : (-1 : ℂ) ∈ ℓ := by norm_num [ℓ]
    have hz : (0 : ℂ) ∈ u := by norm_num [u]
    change ∃ v w : ℂ, v ∈ S ∧ w ∈ S ∧
      connectedComponentIn S v ≠ connectedComponentIn S w ∧
      _ ⊆ connectedComponentIn S v ∧ _ ⊆ connectedComponentIn S w
    refine ⟨-1, 0, hℓS hn, huS hz, ?_, ?_, ?_⟩
    · intro he
      have hN := mem_connectedComponentIn (hℓS hn)
      have hZ := mem_connectedComponentIn (huS hz)
      rw [← he] at hZ
      have hD : OrdConnected (Complex.re '' connectedComponentIn S (-1)) :=
        (isPreconnected_connectedComponentIn.image re continuous_re.continuousOn).ordConnected
      have hn' : (-1 : ℝ) ∈ Complex.re '' connectedComponentIn S (-1) :=
        ⟨-1, hN, by simp⟩
      have hz' : (0 : ℝ) ∈ Complex.re '' connectedComponentIn S (-1) :=
        ⟨0,hZ, by simp⟩
      obtain ⟨w, hw, hEq⟩ := hD.out hn' hz' (by norm_num : (-1/2 : ℝ) ∈ Set.Icc (-1 : ℝ) 0)
      exact connectedComponentIn_subset S (-1) hw hEq
    · apply (hl.isPreconnected.subset_connectedComponentIn hn hℓS).trans'
      rintro s ⟨x, hx, n, rfl⟩
      change (-x-(n : ℂ)).re < -1/2
      simp only [sub_re, neg_re, natCast_re]
      linarith [ha x hx, (show 0 ≤ (n : ℝ) by positivity)]
    · apply (hu.isPreconnected.subset_connectedComponentIn hz huS).trans'
      rintro s ⟨n, rfl⟩
      change -1/2 < (n : ℂ).re
      have hn₀ : 0 ≤ (n : ℝ) := by positivity
      simpa only [natCast_re] using (show (-1/2 : ℝ) < n by linarith)
  · refine ⟨-1/2,-1/2,.of_forall ?_,.of_forall ?_⟩ <;> intro t <;>
      simp only [halfVertical, ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat, neg_div]

/-- Compare the translated contour radius with the translation and height. -/
private theorem halfVertical_comparison {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    r / 2 ≤ ‖(r : ℂ) + halfVertical v‖ ∧
      ‖(r : ℂ) + halfVertical v‖ ≤ r * (1 + |v|) := by
  have hre : ((r : ℂ) + halfVertical v).re = r - 1/2 := by simp [sub_eq_add_neg, neg_div]
  have him : ((r : ℂ) + halfVertical v).im = v := by simp
  have hRp : 0 ≤ r - 1/2 := by linarith
  constructor
  · have H := re_le_norm ((r : ℂ) + halfVertical v)
    rw [hre] at H
    linarith
  · have H := norm_le_abs_re_add_abs_im ((r : ℂ) + halfVertical v)
    rw [hre, him, abs_of_nonneg hRp] at H
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg v)]

/-- Uniform power bound for a gamma quotient on translated lines. -/
private theorem eventually_norm_translatedHalfVertical_Gamma_ratio (a b : ℂ) :
    ∃ C > 0, ∀ᶠ r : ℝ in atTop, ∀ v : ℝ,
      ‖Gamma ((r : ℂ)+halfVertical v+a) / Gamma ((r : ℂ)+halfVertical v+b)‖ ≤
        C * ‖(r : ℂ)+halfVertical v‖ ^ (a-b).re := by
  obtain ⟨C,R,hC,hR,h⟩ := DLMF.Gamma.exists_norm_Gamma_ratio_rightHalfPlane_le a b
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (R+1)] with r hr v
  have H := re_le_norm ((r : ℂ) + halfVertical v)
  simp only [add_re, ofReal_re, halfVertical_re, ← sub_eq_add_neg, neg_div] at H
  exact h _ (by simp only [add_re, ofReal_re, halfVertical_re]; linarith)
    (by linarith)

/-- Power bound for the gamma quotient at large real shifts. -/
private theorem eventually_norm_real_shift_Gamma_ratio_halfVertical (a b : ℂ) :
    ∃ C > 0, ∀ᶠ r : ℝ in atTop, ‖Gamma ((r : ℂ)+a) / Gamma ((r : ℂ)+b)‖ ≤
      C * r ^ (a-b).re := by
  obtain ⟨C,R,hC,hR,h⟩ := DLMF.Gamma.exists_norm_Gamma_ratio_rightHalfPlane_le a b
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have hr₀ : 0 ≤ r := (zero_le_one.trans hR).trans hr
  simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀] using
    h (r : ℂ) (by simpa only [ofReal_re] using hr₀)
      (by simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀] using hr)

/-- Powers of the relative radius grow at most polynomially in height. -/
private theorem exists_translatedHalfVertical_rpow_ratio_bound (d : ℝ) :
    ∃ C ≥ 1, ∃ K : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ v : ℝ,
      (‖(r : ℂ)+halfVertical v‖ / r)^d ≤ C * (1+|v|)^K := by
  by_cases hd : 0 ≤ d
  · obtain ⟨K,hK⟩ := exists_nat_ge d
    refine ⟨1, le_rfl, K, fun r hr v => ?_⟩
    have hrp := zero_lt_one.trans_le hr
    have h := (div_le_iff₀ hrp).2 (by
      simpa only [mul_comm] using (halfVertical_comparison hr v).2)
    rw [one_mul, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) h hd).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) hK)
  · refine ⟨(2 : ℝ)^(-d), Real.one_le_rpow (by norm_num) (by linarith), 0, fun r hr v => ?_⟩
    have hrp := zero_lt_one.trans_le hr
    have h := (le_div_iff₀ hrp).2 (by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using (halfVertical_comparison hr v).1)
    rw [pow_zero, mul_one]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) h (le_of_not_ge hd)

/-- Each normalized gamma pair grows at most polynomially in height. -/
private theorem eventually_bound_Gamma_pair_halfVertical (a b : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ r : ℝ in atTop, ∀ v : ℝ,
      ‖Gamma ((r : ℂ)+b) / Gamma ((r : ℂ)+a) *
        (Gamma ((r : ℂ)+halfVertical v+a) / Gamma ((r : ℂ)+halfVertical v+b))‖ ≤
        C * (1+|v|)^K := by
  obtain ⟨C₁,hC₁,h₁⟩ := eventually_norm_real_shift_Gamma_ratio_halfVertical b a
  obtain ⟨C₂,hC₂,h₂⟩ := eventually_norm_translatedHalfVertical_Gamma_ratio a b
  obtain ⟨D,hD,K,hRatio⟩ := exists_translatedHalfVertical_rpow_ratio_bound (a-b).re
  refine ⟨C₁*C₂*D, by positivity, K, ?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with r hr₁ hr₂ hr v
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [norm_mul]
  calc
    _ ≤ (C₁*r^(b-a).re)*(C₂*‖(r : ℂ)+halfVertical v‖^(a-b).re) :=
      mul_le_mul hr₁ (hr₂ v) (norm_nonneg _) (by positivity)
    _ = C₁*C₂*(‖(r : ℂ)+halfVertical v‖ / r)^(a-b).re := by
      rw [show (b-a).re = -(a-b).re by simp, Real.div_rpow (norm_nonneg _) hr0,
        Real.rpow_neg hr0, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [mul_assoc (C₁*C₂)]
      exact mul_le_mul_of_nonneg_left (hRatio r hr v) (by positivity)

/-- Exponential bound for the base gamma quotient. -/
private theorem eventually_bound_Gamma_base_ratio_halfVertical :
    ∃ C > 0, ∀ᶠ r : ℝ in atTop, ∀ v : ℝ,
      ‖Gamma (r : ℂ) / Gamma ((r : ℂ)+halfVertical v)‖ ≤ C * r * Real.exp (π*|v|/2) := by
  obtain ⟨C,hC,h⟩ := eventually_norm_real_shift_Gamma_ratio_halfVertical 0 (-(1/2 : ℂ))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hr hr₀ v
  have hRe : ((r : ℂ)+halfVertical v).re = r-1/2 := by simp [sub_eq_add_neg, neg_div]
  have hIm : ((r : ℂ)+halfVertical v).im = v := by simp
  have hR : 0 < r-1/2 := by linarith
  have hR' : 0 < r := by linarith
  have hv := norm_inv_Gamma_le_real_mul_exp (z := (r : ℂ)+halfVertical v) (by rw [hRe]; linarith)
  rw [hRe,hIm] at hv
  have hReal := hr
  rw [add_zero, show (r : ℂ) + -(1/2 : ℂ) = ((r-1/2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← ofReal_div, norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.Gamma_pos_of_pos hR') (Real.Gamma_pos_of_pos hR)),
    zero_sub, neg_neg] at hReal
  have he : (1/2 : ℂ).re = (1/2 : ℝ) := by norm_num
  rw [he] at hReal
  have hPow : r^(1/2 : ℝ) ≤ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr₀ (by norm_num : (1/2 : ℝ) ≤ 1)
  rw [div_eq_mul_inv, norm_mul, Complex.Gamma_ofReal, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hR')]
  calc
    _ ≤ Real.Gamma r * ((Real.Gamma (r-1/2))⁻¹ * Real.exp (π*|v|/2)) :=
      mul_le_mul_of_nonneg_left hv (Real.Gamma_pos_of_pos hR').le
    _ = (Real.Gamma r / Real.Gamma (r-1/2)) * Real.exp (π*|v|/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hReal.trans (mul_le_mul_of_nonneg_left hPow hC.le)) (Real.exp_pos _).le

/-- Bound the unpaired lower factor by polynomial and exponential growth. -/
private theorem eventually_bound_extra_lower_Gamma_halfVertical (b : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ r : ℝ in atTop, ∀ v : ℝ,
      ‖Gamma ((r : ℂ)+b) / Gamma ((r : ℂ)+halfVertical v+b)‖ ≤
        C * r * (1+|v|)^K * Real.exp (π*|v|/2) := by
  obtain ⟨C₁,hC₁,K,h₁⟩ := eventually_bound_Gamma_pair_halfVertical 0 b
  obtain ⟨C₂,hC₂,h₂⟩ := eventually_bound_Gamma_base_ratio_halfVertical
  refine ⟨C₁*C₂, by positivity, K, ?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with r hr₁ hr₂ hr v
  have hR : Gamma (r : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using zero_lt_one.trans_le hr)
  have hS : Gamma ((r : ℂ)+halfVertical v) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, ofReal_re, halfVertical_re]; linarith)
  have hF :
      (Gamma ((r : ℂ)+b) / Gamma (r : ℂ) *
        (Gamma ((r : ℂ)+halfVertical v) / Gamma ((r : ℂ)+halfVertical v+b))) *
      (Gamma (r : ℂ) / Gamma ((r : ℂ)+halfVertical v)) =
      Gamma ((r : ℂ)+b) / Gamma ((r : ℂ)+halfVertical v+b) := by
    simp only [div_eq_mul_inv]
    calc
      _ = (Gamma ((r : ℂ)+b) * (Gamma ((r : ℂ)+halfVertical v+b))⁻¹) *
          (Gamma (r : ℂ) * (Gamma (r : ℂ))⁻¹) *
          (Gamma ((r : ℂ)+halfVertical v) * (Gamma ((r : ℂ)+halfVertical v))⁻¹) := by ring
      _ = _ := by simp [hR,hS]
  rw [← hF, norm_mul]
  have H := hr₁ v
  simp only [add_zero] at H
  calc
    _ ≤ (C₁ * (1+|v|)^K) * (C₂ * r * Real.exp (π*|v|/2)) :=
      mul_le_mul H (hr₂ v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Upper parameters with a common shift on the paired entries. -/
private def shiftedUpper (A : Multiset ℂ) (C : Multiset (ℂ × ℂ)) (r : ℝ) : Multiset ℂ :=
  shiftParameters (C.map Prod.fst) r + A

/-- Lower parameters with one additional shifted entry. -/
private def shiftedLower (B : Multiset ℂ) (C : Multiset (ℂ × ℂ)) (b : ℂ) (r : ℝ) : Multiset ℂ :=
  shiftParameters (C.map Prod.snd) r + (b + r) ::ₘ B

/-- Normalized gamma quotient for one shifted pair. -/
private def gammaPairRatio (r : ℝ) (s : ℂ) (p : ℂ × ℂ) : ℂ :=
  Gamma ((r : ℂ)+p.2) / Gamma ((r : ℂ)+p.1) *
    (Gamma ((r : ℂ)+s+p.1) / Gamma ((r : ℂ)+s+p.2))

/-- Polynomial growth bound for the product of shifted gamma pairs. -/
private theorem eventually_bound_Gamma_pairs_halfVertical (C : Multiset (ℂ × ℂ)) :
    ∃ M > 0, ∃ K : ℕ, ∀ᶠ r : ℝ in atTop, ∀ v : ℝ,
      ‖(C.map (gammaPairRatio r (halfVertical v))).prod‖ ≤ M * (1+|v|)^K := by
  induction C using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, 0, .of_forall fun _ _ => by simp⟩
  | cons p C ih =>
    obtain ⟨M, hM, K, h⟩ := ih
    obtain ⟨M', hM', K', h'⟩ := eventually_bound_Gamma_pair_halfVertical p.1 p.2
    refine ⟨M'*M, mul_pos hM' hM, K'+K, ?_⟩
    filter_upwards [h,h'] with r hr hr' v
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_add]
    calc
      _ ≤ (M' * (1 + |v|)^K') * (M * (1 + |v|)^K) :=
        mul_le_mul (hr' v) (hr v) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The upper real parts eventually exceed one half. -/
private theorem eventually_shiftedUpper_re (A : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (hA : ∀ a ∈ A, 1/2 < a.re) :
    ∀ᶠ r : ℝ in atTop, ∀ a ∈ shiftedUpper A C r, 1/2 < a.re := by
  have H (p : ℂ × ℂ) : ∀ᶠ r : ℝ in atTop, 1/2 < (p.1 + (r : ℂ)).re := by
    filter_upwards [eventually_gt_atTop (1/2-p.1.re)] with r hr
    simp only [add_re, ofReal_re]
    linarith
  filter_upwards [C.toFinset.eventually_all.mpr fun p _ => H p] with r hr a ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Multiset.mem_map.mp hx with ⟨p,hp,rfl⟩
    exact hr p (Multiset.mem_toFinset.mpr hp)
  · exact hA a ha

/-- Positive real parts ensure regular lower parameters. -/
private theorem regular_of_re_pos {A : Multiset ℂ} (ha : ∀ a ∈ A, 0 < a.re) :
    LowerParametersRegular A := by
  intro x hx n he
  have h := ha x hx
  rw [he, neg_re, natCast_re] at h
  linarith [(show 0 ≤ (n : ℝ) by positivity)]

/-- The partially shifted lower parameters are eventually regular. -/
private theorem eventually_shiftedLower_regular (B : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (b : ℂ) (hB : LowerParametersRegular B) :
    ∀ᶠ r : ℝ in atTop, LowerParametersRegular (shiftedLower B C b r) := by
  have H (p : ℂ) : ∀ᶠ r : ℝ in atTop, 0 < (p + (r : ℂ)).re := by
    filter_upwards [eventually_gt_atTop (-p.re)] with r hr
    simpa [add_re, ofReal_re] using (show 0 < p.re + r by linarith)
  filter_upwards [C.toFinset.eventually_all.mpr fun p _ => H p.2, H b] with r hr hb x hx n
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_map.mp hx with ⟨y,hy,rfl⟩
    rcases Multiset.mem_map.mp hy with ⟨p,hp,rfl⟩
    intro he
    have := hr p (Multiset.mem_toFinset.mpr hp)
    rw [he, neg_re, natCast_re] at this
    linarith [(show 0 ≤ (n : ℝ) by positivity)]
  · rcases Multiset.mem_cons.mp hx with rfl | hx
    · intro he
      rw [he, neg_re, natCast_re] at hb
      linarith [(show 0 ≤ (n : ℝ) by positivity)]
    · exact hB x hx n

/-- Gamma products multiply under multiset addition. -/
private theorem gammaProduct_add (A B : Multiset ℂ) :
    gammaProduct (A+B) = gammaProduct A * gammaProduct B := by
  simp [gammaProduct]

/-- Extract one gamma factor from the product. -/
private theorem gammaProduct_cons (x : ℂ) (A : Multiset ℂ) :
    gammaProduct (x ::ₘ A) = Gamma x * gammaProduct A := by simp [gammaProduct]

/-- Expand a gamma product after successive shifts of paired parameters. -/
private theorem gammaProduct_shift_pair (C : Multiset (ℂ × ℂ))
    (f : ℂ × ℂ → ℂ) (r s : ℂ) :
    gammaProduct (shiftParameters (shiftParameters (C.map f) r) s) =
      (C.map fun p => Gamma (r+s+f p)).prod := by
  simp only [gammaProduct, shiftParameters, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  change Gamma (f p + r + s) = Gamma (r+s+f p)
  congr 1
  ring

/-- Evaluate the paired gamma product with second shift zero. -/
private theorem gammaProduct_shift_pair_zero (C : Multiset (ℂ × ℂ))
    (f : ℂ × ℂ → ℂ) (r : ℂ) :
    gammaProduct (shiftParameters (C.map f) r) = (C.map fun p => Gamma (r+f p)).prod := by
  simpa only [shiftParameters, Multiset.map_id', add_zero] using
    gammaProduct_shift_pair C f r 0

/-- Separate the shifted and fixed upper gamma products. -/
private theorem gammaProduct_shift_shiftedUpper (A : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (r : ℝ) (s : ℂ) :
    gammaProduct (shiftParameters (shiftedUpper A C r) s) =
      (C.map fun p => Gamma ((r : ℂ)+s+p.1)).prod * gammaProduct (shiftParameters A s) := by
  rw [shiftedUpper, show shiftParameters (shiftParameters (C.map Prod.fst) r + A) s =
    shiftParameters (shiftParameters (C.map Prod.fst) r) s + shiftParameters A s by
      exact Multiset.map_add _ _ _, gammaProduct_add, gammaProduct_shift_pair]

/-- Extract the extra lower gamma factor and separate paired parameters. -/
private theorem gammaProduct_shift_shiftedLower (B : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (b : ℂ) (r : ℝ) (s : ℂ) :
    gammaProduct (shiftParameters (shiftedLower B C b r) s) =
      (C.map fun p => Gamma ((r : ℂ)+s+p.2)).prod *
        (Gamma ((r : ℂ)+s+b) * gammaProduct (shiftParameters B s)) := by
  rw [shiftedLower, show shiftParameters (shiftParameters (C.map Prod.snd) r + (b + r) ::ₘ B) s =
    shiftParameters (shiftParameters (C.map Prod.snd) r) s + (b + r + s) ::ₘ shiftParameters B s by
      simp only [shiftParameters, Multiset.map_add, Multiset.map_cons],
    gammaProduct_add, gammaProduct_shift_pair, gammaProduct_cons,
    show b+(r : ℂ)+s = r+s+b by ring]

/-- Factor the normalized Barnes integrand into fixed and shifted parts. -/
private theorem normalized_barnesKernelLog_partial (A B : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (b : ℂ) (r : ℝ) (v : ℝ) (w : ℂ) :
    (gammaProduct (shiftedLower B C b r) / (2 * π * I * gammaProduct (shiftedUpper A C r))) *
      (I * barnesKernelLog (shiftedUpper A C r) (shiftedLower B C b r) w (halfVertical v)) =
    (gammaProduct B / (2 * π * I * gammaProduct A)) * (I * barnesKernelLog A B w (halfVertical v)) *
      ((C.map (gammaPairRatio r (halfVertical v))).prod *
        (Gamma ((r : ℂ)+b) / Gamma ((r : ℂ)+halfVertical v+b))) := by
  rw [barnesKernelLog, barnesKernelLog, gammaProduct_shift_shiftedUpper,
    gammaProduct_shift_shiftedLower]
  rw [shiftedUpper, shiftedLower, gammaProduct_add, gammaProduct_add, gammaProduct_cons,
    gammaProduct_shift_pair_zero, gammaProduct_shift_pair_zero]
  have hC : (C.map (gammaPairRatio r (halfVertical v))).prod =
      ((C.map fun p => Gamma ((r : ℂ)+p.2)).prod / (C.map fun p => Gamma ((r : ℂ)+p.1)).prod) *
        ((C.map fun p => Gamma ((r : ℂ)+halfVertical v+p.1)).prod /
          (C.map fun p => Gamma ((r : ℂ)+halfVertical v+p.2)).prod) :=
    Multiset.prod_map_mul.trans (by rw [Multiset.prod_map_div, Multiset.prod_map_div])
  rw [hC]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [show b + (r : ℂ) = r + b by ring]
  ring

/-- Normalized Barnes integrand along the line through −1/2. -/
private def normalizedHalfVerticalKernel (A B : Multiset ℂ) (w : ℂ) (v : ℝ) : ℂ :=
  (gammaProduct B / (2 * π * I * gammaProduct A)) * (I * barnesKernelLog A B w (halfVertical v))

/-- Translating the logarithmic argument multiplies the norm by an exponential. -/
private theorem norm_normalizedHalfVerticalKernel_add (A B : Multiset ℂ)
    (w q : ℂ) (v : ℝ) :
    ‖normalizedHalfVerticalKernel A B (w+q) v‖ =
      ‖normalizedHalfVerticalKernel A B w v‖ * Real.exp ((halfVertical v * q).re) := by
  simp only [normalizedHalfVerticalKernel, barnesKernelLog, mul_add, exp_add]
  simp only [norm_mul, norm_exp, mul_assoc]

/-- Absolute integrability of the normalized vertical integrand. -/
private theorem integrable_norm_normalizedHalfVerticalKernel {A B : Multiset ℂ}
    (hA : ∀ a ∈ A, 1/2 < a.re) {w : ℂ}
    (hw : |w.im| < (A.card+1-B.card : ℝ)*π/2) :
    Integrable (fun v => ‖normalizedHalfVerticalKernel A B w v‖) := by
  have h := integrable_barnesKernelLog_of_verticalContour
    (b := B) (w := w) (regular_of_re_pos fun x hx => by linarith [hA x hx])
    (halfVertical_contour hA) hw
  simp only [(hasDerivAt_halfVertical _).deriv] at h
  exact (h.const_mul (gammaProduct B / (2*π*I*gammaProduct A))).norm

/-- Any positive exponential dominates polynomial growth on the positive ray. -/
private theorem pow_one_add_le_const_mul_exp {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ M > 0, ∀ u : ℝ, 0 ≤ u → (1+u)^K ≤ M * Real.exp (ε*u) := by
  let M := (K.factorial : ℝ) / ε^K * Real.exp ε
  refine ⟨M, by dsimp [M]; positivity, fun u hu => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε*(1+u)) (by positivity) K
  rw [mul_pow] at h
  have hk : 0 < (K.factorial : ℝ) := by positivity
  have he : 0 < ε^K := pow_pos hε _
  have g : (1+u)^K ≤ ((K.factorial : ℝ) / ε^K) * Real.exp (ε*(1+u)) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ he).2 (by simpa only [mul_comm] using (div_le_iff₀ hk).1 h)
  convert g using 1
  dsimp [M]
  rw [show ε*(1+u) = ε+ε*u by ring, Real.exp_add, mul_assoc]

/-- An integrable majorant for the weighted vertical integrand. -/
private theorem exists_integrable_halfVertical_majorant (A B : Multiset ℂ)
    (hAB : A.card = B.card+2) (hA : ∀ a ∈ A, 1/2 < a.re)
    (w : ℂ) (hw : |w.im| < π) (K : ℕ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ v, 0 ≤ g v) ∧
      ∀ v, ‖normalizedHalfVerticalKernel A B w v‖ * (1+|v|)^K *
        Real.exp (π*|v|/2) ≤ g v := by
  let ε := (π - |w.im|)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr hw) two_pos
  let η := π/2+ε
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hGap : (A.card+1-B.card : ℝ)*π/2 = π + π/2 := by
    have H : (A.card : ℝ) = B.card+2 := by exact_mod_cast hAB
    rw [H]
    ring
  have h₁ : |(w-(η : ℂ)*I).im| < (A.card+1-B.card : ℝ)*π/2 := by
    rw [hGap]
    refine (abs_sub _ _).trans_lt ?_
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
    rw [abs_of_nonneg hη]
    dsimp [η, ε]
    linarith
  have h₂ : |(w+(η : ℂ)*I).im| < (A.card+1-B.card : ℝ)*π/2 := by
    rw [hGap]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_of_nonneg hη]
    dsimp [η, ε]
    linarith
  obtain ⟨M,hM,hPow⟩ := pow_one_add_le_const_mul_exp hε K
  let g : ℝ → ℝ := fun v =>
    ‖normalizedHalfVerticalKernel A B (w-(η:ℂ)*I) v‖ +
      ‖normalizedHalfVerticalKernel A B (w+(η:ℂ)*I) v‖
  refine ⟨fun v => M * g v, ((integrable_norm_normalizedHalfVerticalKernel hA h₁).add
    (integrable_norm_normalizedHalfVerticalKernel hA h₂)).const_mul M,
    fun v => mul_nonneg hM.le (add_nonneg (norm_nonneg _) (norm_nonneg _)), fun v => ?_⟩
  have hAExp : ((halfVertical v) * ((η:ℂ)*I)).re = -η*v := by
    simp [mul_re, mul_im, halfVertical_re, halfVertical_im]
    ring
  have hShift : ‖normalizedHalfVerticalKernel A B w v‖ * Real.exp (η*|v|) ≤ g v := by
    dsimp [g]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv, sub_eq_add_neg, norm_normalizedHalfVerticalKernel_add,
        mul_neg, neg_re, hAExp, neg_mul, neg_neg]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [abs_of_nonpos (le_of_not_ge hv), norm_normalizedHalfVerticalKernel_add, hAExp]
      rw [mul_neg, neg_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
  calc
    _ ≤ ‖normalizedHalfVerticalKernel A B w v‖ * (M * Real.exp (ε*|v|)) *
          Real.exp (π*|v|/2) := by gcongr; exact hPow _ (abs_nonneg _)
    _ = M * (‖normalizedHalfVerticalKernel A B w v‖ * Real.exp (η*|v|)) := by
      rw [show η*|v| = ε*|v| + π*|v|/2 by dsimp [η]; ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hShift hM.le

/-- Uniform bound for the partially shifted function on a logarithmic strip. -/
private theorem eventually_norm_partial_of_log_strip (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b : ℂ)
    (hAB : A.card = B.card+2) (hA : ∀ a ∈ A, 1/2 < a.re)
    (hB : LowerParametersRegular B) (w : ℂ) (hw : |w.im| < π) :
    ∃ M > 0, ∀ᶠ r : ℝ in atTop, ∀ u : ℝ,
      ‖generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r)
        (-Complex.exp (w + (u : ℂ)))‖ ≤ M * r * Real.exp (-u/2) := by
  obtain ⟨M₁,hM₁,K₁,h₁⟩ := eventually_bound_Gamma_pairs_halfVertical C
  obtain ⟨M₂,hM₂,K₂,h₂⟩ := eventually_bound_extra_lower_Gamma_halfVertical b
  obtain ⟨g,hg,hg₀,hg'⟩ := exists_integrable_halfVertical_majorant A B hAB hA w hw (K₁+K₂)
  have hgI : 0 ≤ ∫ v, g v := integral_nonneg hg₀
  refine ⟨M₁*M₂*(1+∫ v, g v), by positivity, ?_⟩
  filter_upwards [h₁,h₂,eventually_shiftedUpper_re A C hA, eventually_shiftedLower_regular B C b hB,
    eventually_ge_atTop 1] with r hr₁ hr₂ hrA hrB hr u
  let a' := shiftedUpper A C r
  let b' := shiftedLower B C b r
  have hc : a'.card = b'.card + 1 := by
    simp only [a', b', shiftedUpper, shiftedLower, shiftParameters, Multiset.card_add,
      Multiset.card_cons, Multiset.card_map, hAB]
    omega
  have hθ : |(w+(u : ℂ)).im| < (a'.card+1-b'.card : ℝ)*π/2 := by
    have H : (a'.card : ℝ) = b'.card+1 := by exact_mod_cast hc
    rw [H, show ((b'.card : ℝ) + 1 + 1 - b'.card)*π/2 = π by ring]
    simpa only [add_im, ofReal_im, add_zero] using hw
  have Ha := regular_of_re_pos fun x hx => by linarith [hrA x hx]
  have HL := halfVertical_contour hrA
  have H := (generalizedHypergeometric_barnes_vertical a' b' Ha hrB halfVertical HL
    (w+(u : ℂ)) (by omega) hθ).2 hc.le
  rw [← H, barnesHypergeometricLog_eq_integral
    (integrable_barnesKernelLog_of_verticalContour Ha HL hθ)]
  simp only [(hasDerivAt_halfVertical _).deriv]
  change ‖∫ v, normalizedHalfVerticalKernel a' b' (w+(u : ℂ)) v‖ ≤ _
  let M := (M₁*M₂)*r*Real.exp (-u/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    _ ≤ ∫ v, M*g v := by
      apply norm_integral_le_of_norm_le (hg.const_mul M)
      refine ae_of_all _ fun v => ?_
      rw [norm_normalizedHalfVerticalKernel_add]
      have hWeight : (halfVertical v * (u : ℂ)).re = -u/2 := by
        simp only [mul_re, halfVertical_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        ring
      rw [hWeight, show normalizedHalfVerticalKernel a' b' w v =
          normalizedHalfVerticalKernel A B w v *
          ((C.map (gammaPairRatio r (halfVertical v))).prod *
            (Gamma ((r : ℂ)+b) / Gamma ((r : ℂ)+halfVertical v+b))) by
        exact normalized_barnesKernelLog_partial A B C b r v w]
      simp only [norm_mul]
      calc
        _ ≤ ‖normalizedHalfVerticalKernel A B w v‖ * ((M₁*(1+|v|)^K₁) *
            (M₂*r*(1+|v|)^K₂*Real.exp (π*|v|/2))) * Real.exp (-u/2) := by
          gcongr
          · exact hr₁ v
          · exact hr₂ v
        _ = M * (‖normalizedHalfVerticalKernel A B w v‖ * (1+|v|)^(K₁+K₂) *
            Real.exp (π*|v|/2)) := by dsimp [M]; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hg' v) hM
    _ ≤ _ := by
      rw [integral_const_mul]
      have h' := mul_le_mul_of_nonneg_left (show (∫ v, g v) ≤ 1 + ∫ v, g v by linarith) hM
      convert h' using 1
      dsimp [M]
      ring

/-- Geometric bound for a quotient of shifted rising factorials. -/
private theorem eventually_norm_pochhammer_pair_le (a b : ℂ) {S : ℝ} (hS : 1 < S) :
    ∀ᶠ r : ℝ in atTop, ∀ n : ℕ,
      ‖pochhammer (a+r) n / pochhammer (b+r) n‖ ≤ S^n := by
  let R := ‖b‖ + ‖a-b‖/(S-1) + 1
  filter_upwards [eventually_ge_atTop R] with r hr
  have hr' : ‖b‖ + ‖a-b‖/(S-1)+1 ≤ r := hr
  have hD (j : ℕ) : 0 < ‖b + (r : ℂ) + j‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [add_re, ofReal_re, natCast_re]
    linarith [neg_abs_le b.re, abs_re_le_norm b, div_nonneg (norm_nonneg (a-b))
      (sub_nonneg.mpr hS.le), (show 0 ≤ (j:ℝ) by positivity)]
  have hN (j : ℕ) : ‖a+(r:ℂ)+j‖ ≤ S*‖b+(r:ℂ)+j‖ := by
    have H := norm_add_le (a-b) (b + (r:ℂ) + j)
    rw [show a-b+(b+(r:ℂ)+j) = a+r+j by ring] at H
    have hR : ‖a-b‖/(S-1) ≤ ‖b+(r:ℂ)+j‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp only [add_re, ofReal_re, natCast_re]
      linarith [neg_abs_le b.re, abs_re_le_norm b, (show 0 ≤ (j:ℝ) by positivity)]
    have hR' := (div_le_iff₀ (sub_pos.mpr hS)).1 hR
    nlinarith
  intro n
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm, norm_mul, pow_succ]
    exact mul_le_mul ih (by rw [norm_div]; exact (div_le_iff₀ (hD n)).2 (hN n))
      (norm_nonneg _) (by positivity)

/-- Rising factorial quotient for one shifted parameter pair. -/
private def pochhammerPairRatio (r : ℝ) (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  pochhammer (p.1+r) n / pochhammer (p.2+r) n

/-- Geometric bound for the product of shifted rising factorial quotients. -/
private theorem eventually_norm_pochhammer_pairs_le (C : Multiset (ℂ × ℂ)) {S : ℝ}
    (hS : 1 < S) :
    ∀ᶠ r : ℝ in atTop, ∀ n : ℕ,
      ‖(C.map (pochhammerPairRatio r n)).prod‖ ≤ (S^C.card)^n := by
  induction C using Multiset.induction_on with
  | empty => exact .of_forall fun _ _ => by simp
  | cons p C ih =>
    filter_upwards [eventually_norm_pochhammer_pair_le p.1 p.2 hS, ih] with r hr hr' n
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ S,
      mul_pow]
    rw [mul_comm ((S^C.card)^n)]
    exact mul_le_mul (hr n) (hr' n) (norm_nonneg _) (by positivity)

/-- A shifted denominator eventually dominates a fixed rising factorial. -/
private theorem eventually_norm_pochhammer_fixed_over_shift_le (a b : ℂ) :
    ∀ᶠ r : ℝ in atTop, ∀ n : ℕ, ‖pochhammer a n / pochhammer (b+r) n‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (‖a‖+‖b‖+1)] with r hr n
  have hN (j : ℕ) : ‖a+j‖ ≤ ‖b+(r:ℂ)+j‖ := by
    apply ((norm_add_le a (j:ℂ)).trans _).trans (Complex.re_le_norm _)
    simp only [norm_natCast, add_re, ofReal_re, natCast_re]
    linarith [neg_abs_le b.re, abs_re_le_norm b]
  have hD (j : ℕ) : 0 < ‖b+(r:ℂ)+j‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp only [add_re, ofReal_re, natCast_re]
    linarith [norm_nonneg a, neg_abs_le b.re, abs_re_le_norm b,
      (show 0 ≤ (j:ℝ) by positivity)]
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm, norm_mul, ← one_mul (1:ℝ)]
    exact mul_le_mul ih (by rw [norm_div, div_le_one (hD n)]; exact hN n)
      (norm_nonneg _) zero_le_one

/-- Extract one upper and one lower factor from the series coefficient. -/
private theorem generalizedHypergeometricCoeff_partial_cons
    (a b : ℂ) (A B : Multiset ℂ) (C : Multiset (ℂ × ℂ)) (r : ℝ) (n : ℕ) :
    generalizedHypergeometricCoeff (shiftedUpper (a ::ₘ A) C r) (shiftedLower B C b r) n =
      generalizedHypergeometricCoeff A B n * (C.map (pochhammerPairRatio r n)).prod *
        (pochhammer a n / pochhammer (b+r) n) := by
  have hC :
    (C.map (pochhammerPairRatio r n)).prod =
      (C.map (fun p => pochhammer (p.1+r) n)).prod /
        (C.map (fun p => pochhammer (p.2+r) n)).prod := by
    exact Multiset.prod_map_div
  rw [hC]
  simp only [generalizedHypergeometricCoeff, shiftedUpper, shiftedLower, shiftParameters,
    pochhammerProduct, Multiset.map_add, Multiset.prod_add, Multiset.map_cons,
    Multiset.prod_cons, Multiset.map_map, Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Uniform bound for the partially shifted series inside a disk. -/
private theorem eventually_norm_partial_of_disk {A B : Multiset ℂ}
    (C : Multiset (ℂ × ℂ)) (b : ℂ) (hAB : A.card = B.card+2)
    (hB : LowerParametersRegular B) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ M > 0, ∀ᶠ r : ℝ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r) ((t : ℂ)*z)‖ ≤ M := by
  have hA : A ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hAB
    omega
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hA
  obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
  have hc : A'.card ≤ B.card+1 := by simp only [Multiset.card_cons] at hAB; omega
  obtain ⟨q,hqz,hq₁⟩ := exists_between hz
  have hq₀ : 0 < q := (norm_nonneg _).trans_lt hqz
  obtain ⟨S,hS,hSq⟩ : ∃ S : ℝ, 1 < S ∧ S^C.card*‖z‖ < q := by
    have hcont : Continuous fun S : ℝ => S^C.card*‖z‖ :=
      (continuous_id.pow _).mul continuous_const
    have H : ∀ᶠ S : ℝ in 𝓝 (1 : ℝ), S^C.card*‖z‖ < q := by
      exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hqz)
    have hS : ∀ᶠ S : ℝ in 𝓝[Set.Ioi 1] 1, 1 < S := self_mem_nhdsWithin
    have h' : ∀ᶠ S : ℝ in 𝓝[Set.Ioi 1] 1, 1 < S ∧ S^C.card*‖z‖ < q :=
      hS.and (H.filter_mono nhdsWithin_le_nhds)
    exact h'.exists
  let g : ℕ → ℝ := fun n => ‖generalizedHypergeometricCoeff A' B n * (q:ℂ)^n‖
  have hg : Summable g :=
    (hasSum_generalizedHypergeometric_of_norm_lt_one hc hB (z := (q:ℂ))
      (by simpa [abs_of_pos hq₀] using hq₁)).summable.norm
  have hg' : 0 ≤ ∑' n,g n := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1+∑' n,g n, by linarith, ?_⟩
  filter_upwards [eventually_norm_pochhammer_pairs_le C hS,
    eventually_norm_pochhammer_fixed_over_shift_le a b,
    eventually_shiftedLower_regular B C b hB] with r hP hL hrB t ht
  have hx : ‖(t:ℂ)*z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have H := hasSum_generalizedHypergeometric_of_norm_lt_one
    (a := shiftedUpper (a ::ₘ A') C r) (b := shiftedLower B C b r)
    (by simp only [shiftedUpper, shiftedLower, shiftParameters, Multiset.card_map,
      Multiset.card_cons, Multiset.card_add] at *; omega)
    hrB (lt_of_le_of_lt hx hz)
  rw [← H.tsum_eq]
  have Hbound (n : ℕ) :
      ‖generalizedHypergeometricCoeff (shiftedUpper (a ::ₘ A') C r)
        (shiftedLower B C b r) n * ((t:ℂ)*z)^n‖ ≤ g n := by
    rw [generalizedHypergeometricCoeff_partial_cons, norm_mul, norm_mul, norm_mul]
    rw [norm_pow]
    calc
      _ ≤ ‖generalizedHypergeometricCoeff A' B n‖ * (S^C.card)^n *
          1 * ‖z‖^n := by gcongr; exact hP n; exact hL n
      _ = ‖generalizedHypergeometricCoeff A' B n‖ * (S^C.card*‖z‖)^n := by
        rw [mul_pow]; ring
      _ ≤ _ := by
        dsimp only [g]; rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq₀.le]
        gcongr
  exact (tsum_of_norm_bounded hg.hasSum Hbound).trans (by linarith)

/-- Bound the shifted function along the segment from zero. -/
private theorem eventually_norm_partial_on_segment (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b : ℂ) (hAB : A.card = B.card+2)
    (hA : ∀ a ∈ A, 1/2 < a.re) (hB : LowerParametersRegular B)
    {z : ℂ} (hz : z ∈ cutPlane) :
    ∃ M > 0, ∀ᶠ r : ℝ in atTop, ∀ t ∈ Set.Ioc (0:ℝ) 1,
      ‖generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r)
        ((t:ℂ)*z)‖ ≤ M * r * t^(-(1/2) : ℝ) := by
  by_cases h : ‖z‖ < 1
  · obtain ⟨M,hM,H⟩ := eventually_norm_partial_of_disk C b hAB hB h
    refine ⟨M,hM,?_⟩
    filter_upwards [H,eventually_ge_atTop 1] with r hr hr' t ht
    have H₀ := hr t (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
    have hR : 1 ≤ t^(-(1/2) : ℝ) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by norm_num : (-(1/2) : ℝ) ≤ 0)
    calc
      _ ≤ M := H₀
      _ ≤ M*r := by simpa using mul_le_mul_of_nonneg_left hr' hM.le
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hR (mul_nonneg hM.le (zero_le_one.trans hr'))
  · have hs : -z ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra! h'
      simp only [neg_re, neg_im, neg_eq_zero] at h'
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h'.2])
      have hzR : 1 ≤ z.re := by
        have hR : 0 ≤ z.re := by linarith [h'.1]
        calc
          1 ≤ ‖z‖ := le_of_not_gt h
          _ = ‖(z.re:ℂ)‖ := congrArg norm hzr
          _ = z.re := by rw [norm_real, Real.norm_of_nonneg hR]
      rw [mem_cutPlane, mem_slitPlane_iff] at hz
      simp only [sub_re, one_re, sub_im, one_im, h'.2, sub_zero, ne_eq, not_true,
        or_false] at hz
      linarith
    have hw : |(Complex.log (-z)).im| < π := by
      simpa only [Complex.log_im] using Complex.abs_arg_lt_pi_of_mem_slitPlane hs
    obtain ⟨M,hM,H⟩ := eventually_norm_partial_of_log_strip A B C b hAB hA hB
      (Complex.log (-z)) hw
    refine ⟨M,hM,H.mono fun r hr t ht => ?_⟩
    specialize hr (Real.log t)
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hs), ← Complex.ofReal_exp,
      Real.exp_log ht.1, show -(-z*(t:ℂ)) = (t:ℂ)*z by ring] at hr
    rw [Real.rpow_def_of_pos ht.1, show Real.log t * (-(1/2)) = -Real.log t/2 by ring]
    exact hr

/-- Inverse power bound for the partially shifted Pochhammer quotient. -/
private theorem eventually_pochhammerProduct_partial_ratio_le (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b : ℂ) (n : ℕ) :
    ∃ M > 0, ∀ᶠ r : ℝ in atTop,
      ‖pochhammerProduct (shiftedUpper A C r) n /
        pochhammerProduct (shiftedLower B C b r) n‖ ≤ M / r^n := by
  let V := ‖pochhammerProduct A n / pochhammerProduct B n‖
  refine ⟨(V+1)*((2:ℝ)^C.card)^n*2^n, by dsimp [V]; positivity, ?_⟩
  filter_upwards [eventually_norm_pochhammer_pairs_le C (show (1:ℝ) < 2 by norm_num),
    eventually_ge_atTop (2*‖b‖+1)] with r hP hr
  have hr' : 0 < r := by linarith [norm_nonneg b]
  have hD (j : ℕ) : r/2 ≤ ‖b+(r:ℂ)+j‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [add_re, ofReal_re, natCast_re]
    linarith [neg_abs_le b.re, abs_re_le_norm b, (show 0 ≤ (j:ℝ) by positivity)]
  have hD' : (r/2)^n ≤ ‖pochhammer (b+r) n‖ := by
    induction n with
    | zero => simp [pochhammer_zero]
    | succ n ih =>
      rw [pow_succ, pochhammer_succ, norm_mul]
      exact mul_le_mul ih (hD _) (by positivity) (norm_nonneg _)
  have he : pochhammerProduct (shiftedUpper A C r) n / pochhammerProduct (shiftedLower B C b r) n =
      (pochhammerProduct A n / pochhammerProduct B n) *
        (C.map (pochhammerPairRatio r n)).prod * (pochhammer (b+r) n)⁻¹ := by
    have hC :
        (C.map (pochhammerPairRatio r n)).prod =
          (C.map (fun p => pochhammer (p.1+r) n)).prod /
            (C.map (fun p => pochhammer (p.2+r) n)).prod := Multiset.prod_map_div
    rw [hC]
    simp only [shiftedUpper, shiftedLower, shiftParameters, pochhammerProduct, Multiset.map_add,
      Multiset.prod_add, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
      Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, norm_mul, norm_mul, norm_inv]
  change V * _ * _ ≤ _
  calc
    _ ≤ (V+1) * ((2:ℝ)^C.card)^n * ((r/2)^n)⁻¹ := by
      gcongr
      · linarith
      · exact hP n
    _ = _ := by rw [div_pow, inv_div, ← mul_div_assoc]

/-- Natural shifts preserve lower parameter regularity. -/
private theorem shiftParameters_regular_nat {B : Multiset ℂ}
    (hB : LowerParametersRegular B) (n : ℕ) :
    LowerParametersRegular (shiftParameters B n) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hb
  exact not_neg_nat_add_nat (hB x hx) n

/-- Distribute an additional shift over the upper parameters. -/
private theorem shiftParameters_shiftedUpper (A : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (r : ℝ) (s : ℂ) :
    shiftParameters (shiftedUpper A C r) s =
      shiftedUpper (shiftParameters A s) (C.map fun p => (p.1+s,p.2+s)) r := by
  simp only [shiftedUpper, shiftParameters, Multiset.map_add, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  change p.1 + (r:ℂ) + s = p.1 + s + r
  ring

/-- Distribute an additional shift over the lower parameters. -/
private theorem shiftParameters_shiftedLower (B : Multiset ℂ) (C : Multiset (ℂ × ℂ))
    (b : ℂ) (r : ℝ) (s : ℂ) :
    shiftParameters (shiftedLower B C b r) s =
      shiftedLower (shiftParameters B s) (C.map fun p => (p.1+s,p.2+s)) (b+s) r := by
  simp only [shiftedLower, shiftParameters, Multiset.map_add, Multiset.map_cons,
    Multiset.map_map, show b+(r:ℂ)+s = b+s+r by ring]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  change p.2 + (r:ℂ) + s = p.2 + s + r
  ring

/-- The regular hypergeometric series takes value one at zero. -/
private theorem generalizedHypergeometric_zero_of_regular {A B : Multiset ℂ}
    (hAB : A.card ≤ B.card+1) (hB : LowerParametersRegular B) :
    generalizedHypergeometric A B 0 = 1 := by
  rw [← (hasSum_generalizedHypergeometric_of_norm_lt_one hAB hB (z := 0) (by simp)).tsum_eq,
      tsum_eq_single 0]
  · simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero,
      Multiset.map_const', Nat.factorial_zero]
  · intro j hj
    rw [zero_pow hj, mul_zero]

/-- Taylor expansion along a segment with shifted parameters in the remainder. -/
private theorem generalizedHypergeometric_segment_taylor {A B : Multiset ℂ}
    (hAB : A.card ≤ B.card+1) (hB : LowerParametersRegular B)
    {z : ℂ} (hz : z ∈ cutPlane) (n : ℕ) :
    generalizedHypergeometric A B z -
      ∑ j ∈ range (n+1), generalizedHypergeometricCoeff A B j * z^j =
    ∫ t in (0:ℝ)..1, ((1-t)^n / (n.factorial:ℝ)) •
      (z^(n+1) * (pochhammerProduct A (n+1) / pochhammerProduct B (n+1)) *
        generalizedHypergeometric (shiftParameters A (n+1 : ℕ)) (shiftParameters B (n+1 : ℕ))
          ((t:ℂ)*z)) := by
  let F := generalizedHypergeometric A B
  let f : ℝ → ℂ := fun t => F ((t:ℂ)*z)
  have hF : AnalyticOnNhd ℂ F cutPlane := analyticOnNhd_generalizedHypergeometric_cutPlane hAB
  have hc : Continuous (fun t : ℝ => (t:ℂ)*z) := continuous_ofReal.mul continuous_const
  have hopen : IsOpen {t : ℝ | (t:ℂ)*z ∈ cutPlane} := isOpen_cutPlane.preimage hc
  have htCut (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (t:ℂ)*z ∈ cutPlane := by
    simpa only [smul_zero, zero_add, Complex.real_smul] using
      starConvex_zero_cutPlane hz (show 0 ≤ 1-t from sub_nonneg.mpr ht.2) ht.1
        (show 1-t+t = 1 by ring)
  have hReal (j : ℕ) {t : ℝ} (ht : (t:ℂ)*z ∈ cutPlane) :
      iteratedDeriv j f t = z^j * iteratedDeriv j F ((t:ℂ)*z) := by
    induction j generalizing t with
    | zero => simp [f]
    | succ j ih =>
      have he : iteratedDeriv j f =ᶠ[𝓝 t]
          (fun v : ℝ => z^j * iteratedDeriv j F ((v:ℂ)*z)) := by
        have hmem : ∀ᶠ v : ℝ in 𝓝 t, (v:ℂ)*z ∈ cutPlane := hopen.mem_nhds ht
        filter_upwards [hmem] with v hv
        exact ih hv
      have hA : AnalyticOnNhd ℂ (iteratedDeriv j F) cutPlane := by
        rw [iteratedDeriv_eq_iterate]
        exact hF.iterated_deriv j
      have hL : HasDerivAt (fun v : ℂ => v*z) z (t:ℂ) := by
        simpa only [id, one_mul] using (hasDerivAt_id (t:ℂ)).mul_const z
      have hD := ((hA _ ht).differentiableAt.hasDerivAt.comp (t:ℂ) hL).comp_ofReal.const_mul (z^j)
      rw [iteratedDeriv_succ, he.deriv_eq]
      change deriv (fun v : ℝ => z^j * iteratedDeriv j F ((v:ℂ)*z)) t = _
      have hD' : deriv (fun v : ℝ => z^j * iteratedDeriv j F ((v:ℂ)*z)) t =
          z^j * (deriv (iteratedDeriv j F) ((t:ℂ)*z) * z) := by
        simpa only [Function.comp_apply] using hD.deriv
      rw [hD', iteratedDeriv_succ, pow_succ]
      ring
  have hf (k : ℕ) (t : ℝ) (ht : (t:ℂ)*z ∈ cutPlane) : ContDiffAt ℝ k f t := by
    have h₀ : AnalyticAt ℝ F ((t:ℂ)*z) := (hF _ ht).restrictScalars
    have hL : ContDiffAt ℝ k (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
    have h₁ : ContDiffAt ℝ k (fun t : ℝ => (t:ℂ)*z) t := hL.mul contDiffAt_const
    have h₂ : ContDiffAt ℝ k F ((t:ℂ)*z) := h₀.contDiffAt
    have h := h₂.comp t h₁
    exact h
  have hDiff : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc (0:ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hf (n+1) t (htCut t ht)).contDiffWithinAt
  have hDom (t : ℝ) (ht : (t:ℂ)*z ∈ cutPlane) :
      (t:ℂ)*z ∈ generalizedAnalyticDomain A B := by
    unfold generalizedAnalyticDomain
    split_ifs
    · exact mem_univ _
    · exact ht
  have hWithin (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
      iteratedDerivWithin j f (Set.Icc (0:ℝ) 1) t =
        z^j * (pochhammerProduct A j / pochhammerProduct B j *
          generalizedHypergeometric (shiftParameters A j) (shiftParameters B j) ((t:ℂ)*z)) := by
    have hc' := htCut t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hf j t hc') ht,
      hReal _ hc', generalizedHypergeometric_iteratedDeriv hB (Or.inl hAB) _ (hDom t hc')]
  have hTaylor := taylor_integral_remainder hDiff
  rw [Set.uIcc_of_le zero_le_one, taylor_within_apply] at hTaylor
  change f 1 - _ = _ at hTaylor
  have hz1 : f 1 = generalizedHypergeometric A B z := by simp [f,F]
  rw [hz1] at hTaylor
  -- Align the derivative factors in the integral and the Taylor coefficients at zero.
  have hPoly : (∑ j ∈ range (n+1),
      ((j.factorial:ℝ)⁻¹ * (1-(0:ℝ))^j) •
        iteratedDerivWithin j f (Set.Icc (0:ℝ) 1) 0) =
      ∑ j ∈ range (n+1), generalizedHypergeometricCoeff A B j * z^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hWithin j (by simp), Complex.real_smul, generalizedHypergeometricCoeff]
    simp only [sub_zero, one_pow, mul_one, ofReal_inv, ofReal_natCast, ofReal_zero, zero_mul]
    rw [generalizedHypergeometric_zero_of_regular
      (by simpa only [shiftParameters, Multiset.card_map] using hAB)
      (shiftParameters_regular_nat hB j)]
    ring
  rw [hPoly] at hTaylor
  rw [hTaylor]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [hWithin (n+1) ht, mul_assoc]

/-- Compare reciprocal powers at positive infinity. -/
private theorem isBigO_reciprocal_power {m n : ℕ} (hmn : m ≤ n) :
    (fun r : ℝ => 1/r^n) =O[atTop] (fun r : ℝ => 1/r^m) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hr' := zero_lt_one.trans_le hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1:ℝ)/r^n by positivity),
    abs_of_nonneg (show 0 ≤ (1:ℝ)/r^m by positivity), one_mul]
  exact one_div_le_one_div_of_le (pow_pos hr' _) (pow_le_pow_right₀ hr hmn)

/-- The coefficient of degree n decays at least as fast as the inverse nth power. -/
private theorem isBigO_generalizedHypergeometricCoeff_partial (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b z : ℂ) (n : ℕ) :
    (fun r : ℝ => generalizedHypergeometricCoeff (shiftedUpper A C r)
      (shiftedLower B C b r) n * z^n) =O[atTop] (fun r : ℝ => 1/r^n) := by
  obtain ⟨M,hM,H⟩ := eventually_pochhammerProduct_partial_ratio_le A B C b n
  refine IsBigO.of_bound (M * ‖z^n‖ / n.factorial) ?_
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with r hr hr'
  have hr0 := zero_lt_one.trans_le hr'
  rw [generalizedHypergeometricCoeff, ← div_div, norm_mul, norm_div, norm_natCast,
    Real.norm_of_nonneg (show 0 ≤ (1:ℝ)/r^n by positivity)]
  calc
    _ ≤ (M/r^n) / n.factorial * ‖z^n‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hr (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Inverse power estimate for the partial shift Taylor remainder. -/
private theorem isBigO_partial_taylor_remainder (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b : ℂ) (hAB : A.card = B.card+2)
    (hB : LowerParametersRegular B) {z : ℂ} (hz : z ∈ cutPlane)
    (N : ℕ) (hA : ∀ a ∈ A, 1/2 < a.re + (N+1:ℕ)) :
    (fun r : ℝ => generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r) z -
      ∑ n ∈ range (N+1), generalizedHypergeometricCoeff (shiftedUpper A C r)
        (shiftedLower B C b r) n * z^n) =O[atTop] (fun r : ℝ => 1/r^N) := by
  let d := N+1
  let S : Set ℝ := Set.Ioc 0 1
  let g : ℝ → ℝ := fun t => t^(-(1/2) : ℝ)
  let J := ∫ t in S, g t
  have hg : IntegrableOn g S := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hJ : 0 ≤ J := by
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun t ht => Real.rpow_nonneg ht.1.le _))
  have hA' : ∀ x ∈ shiftParameters A d, 1/2 < x.re := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨a,ha,rfl⟩
    simpa [add_re, natCast_re, d] using hA a ha
  have hPC : ∃ K > 0, ∀ᶠ r : ℝ in atTop, ∀ t ∈ S,
      ‖generalizedHypergeometric (shiftParameters (shiftedUpper A C r) d)
        (shiftParameters (shiftedLower B C b r) d) ((t:ℂ)*z)‖ ≤ K * r * g t := by
    simpa only [shiftParameters_shiftedUpper, shiftParameters_shiftedLower] using
      eventually_norm_partial_on_segment (shiftParameters A d) (shiftParameters B d)
        (C.map fun p => (p.1+d,p.2+d)) (b+d)
        (by simpa only [shiftParameters,Multiset.card_map] using hAB)
        hA' (shiftParameters_regular_nat hB d) hz
  obtain ⟨K,hK,hPC⟩ := hPC
  obtain ⟨M,hM,hR⟩ := eventually_pochhammerProduct_partial_ratio_le A B C b d
  let Q := ‖z‖^d * M * K
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine IsBigO.of_bound (Q*(1+J)) ?_
  filter_upwards [hPC,hR,eventually_shiftedLower_regular B C b hB,eventually_ge_atTop (1:ℝ)]
    with r hrP hrR hrB hr
  have hr₀ := zero_lt_one.trans_le hr
  rw [generalizedHypergeometric_segment_taylor
    (by simp only [shiftedUpper, shiftedLower, shiftParameters, Multiset.card_map,
      Multiset.card_cons, Multiset.card_add, hAB]; omega)
    hrB hz N, intervalIntegral.integral_of_le zero_le_one,
    Real.norm_of_nonneg (show 0 ≤ (1:ℝ)/r^N by positivity)]
  calc
    _ ≤ ∫ t in S, (Q/r^N)*g t := by
      apply norm_integral_le_of_norm_le (hg.const_mul (Q/r^N))
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun t ht => ?_
      have ht₀ : 0 < t := ht.1
      have ht₁ : t ≤ 1 := ht.2
      have hWeight : ‖(1-t)^N/(N.factorial:ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1-t)^N/(N.factorial:ℝ))]
        apply (div_le_one (by positivity)).2
        exact (pow_le_one₀ (sub_nonneg.mpr ht₁) (by linarith)).trans
          (by exact_mod_cast Nat.factorial_pos N)
      simp only [norm_smul, norm_mul, norm_pow]
      calc
        _ ≤ 1 * (‖z‖^d * (M/r^d) * (K*r*g t)) := by
          gcongr
          exact hrP t ht
        _ = _ := by
          dsimp only [Q,d]
          rw [pow_succ]
          field_simp [hr₀.ne']
          ring
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (show J ≤ 1+J by linarith) (show 0 ≤ Q/r^N by positivity)
      convert h using 1
      ring

/-- Large parameter expansion for partially shifted parameters. -/
private theorem isBigO_partial_large_parameter (A B : Multiset ℂ)
    (C : Multiset (ℂ × ℂ)) (b : ℂ) (hAB : A.card = B.card+2)
    (hB : LowerParametersRegular B) {z : ℂ} (hz : z ∈ cutPlane) (m : ℕ) :
    (fun r : ℝ => generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r) z -
      ∑ n ∈ range m, generalizedHypergeometricCoeff (shiftedUpper A C r)
        (shiftedLower B C b r) n * z^n) =O[atTop] (fun r : ℝ => 1/r^m) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ a ∈ A.toFinset, ‖a‖ + m + 1)
  have hNonneg : 0 ≤ ∑ a ∈ A.toFinset, ‖a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hm : m ≤ N := by exact_mod_cast (show (m:ℝ) ≤ N by linarith)
  have hA (a : ℂ) (ha : a ∈ A) : 1/2 < a.re + (N+1:ℕ) := by
    have H := single_le_sum (f := fun a : ℂ => ‖a‖) (fun a _ => norm_nonneg a)
      (Multiset.mem_toFinset.mpr ha)
    push_cast
    linarith [neg_abs_le a.re, abs_re_le_norm a, (show 0 ≤ (m:ℝ) by positivity)]
  have H := (isBigO_partial_taylor_remainder A B C b hAB hB hz N hA).trans
    (isBigO_reciprocal_power hm)
  let f (n : ℕ) (r : ℝ) := generalizedHypergeometricCoeff (shiftedUpper A C r)
    (shiftedLower B C b r) n * z^n
  have hTail' : (∑ j ∈ range (N+1-m), f (m+j)) =O[atTop]
      (fun r : ℝ => 1/r^m) := by
    apply IsBigO.sum
    intro j _
    exact (isBigO_generalizedHypergeometricCoeff_partial A B C b z (m+j)).trans
      (isBigO_reciprocal_power (Nat.le_add_right _ _))
  have hTail : (fun r : ℝ => ∑ j ∈ range (N+1-m), f (m+j) r) =O[atTop]
      (fun r : ℝ => 1/r^m) :=
    hTail'.congr_left fun r => Finset.sum_apply r _ _
  refine (H.add hTail).congr_left fun r => ?_
  change generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r) z -
    (∑ j ∈ range (N+1), f j r) + (∑ j ∈ range (N+1-m), f (m+j) r) =
    generalizedHypergeometric (shiftedUpper A C r) (shiftedLower B C b r) z -
      ∑ j ∈ range m, f j r
  have hlen : m+(N+1-m) = N+1 := by omega
  have hsum : (∑ j ∈ range (N+1), f j r) =
      (∑ j ∈ range m, f j r) + (∑ j ∈ range (N+1-m), f (m+j) r) := by
    conv_lhs => rw [← hlen, Finset.sum_range_add]
  rw [hsum]
  ring

/-- Split a finite parameter list into two consecutive blocks. -/
private theorem parametersOfFin_split {p l q : ℕ} (a : Fin p → ℂ) (h : l+q=p) :
    parametersOfFin a =
      parametersOfFin (fun i : Fin l => a ⟨i, by omega⟩) +
      parametersOfFin (fun i : Fin q => a ⟨l+i, by omega⟩) := by
  unfold parametersOfFin
  rw [List.ofFn_congr h.symm a, List.ofFn_add]
  rfl

/-- Shift a finite parameter family entrywise. -/
private theorem shiftParameters_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (s : ℂ) :
    shiftParameters (parametersOfFin a) s = parametersOfFin (fun i => a i + s) := by
  simp only [shiftParameters, parametersOfFin,Multiset.map_coe,List.map_ofFn]; rfl

/-- Decompose partial shifts into pairs and an extra lower parameter. -/
private theorem partialShift_decompose {p : ℕ} (a : Fin (p+1) → ℂ) (b : Fin p → ℂ)
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p)
    (hb : ∀ j : Fin p, k ≤ j.val → ∀ n : ℕ, b j ≠ -n) :
    ∃ (A B : Multiset ℂ) (C : Multiset (ℂ × ℂ)) (b₀ : ℂ),
      A.card = B.card+2 ∧ LowerParametersRegular B ∧
        ∀ r : ℝ, parametersOfFin (generalizedPartialShift a (k-1) r) = shiftedUpper A C r ∧
          parametersOfFin (generalizedPartialShift b k r) = shiftedLower B C b₀ r := by
  let l := k-1
  let aL (j : Fin l) := a ⟨j, by dsimp [l] at *; omega⟩
  let bL (j : Fin l) := b ⟨j, by dsimp [l] at *; omega⟩
  let aR (j : Fin (p+1-l)) := a ⟨l+j, by omega⟩
  let bR (j : Fin (p-k)) := b ⟨k+j, by omega⟩
  let A := parametersOfFin aR
  let B := parametersOfFin bR
  let C : Multiset (ℂ × ℂ) := List.ofFn (fun j => (aL j,bL j))
  let b₀ : ℂ := b ⟨l, by dsimp [l]; omega⟩
  have hAB : A.card = B.card+2 := by
    simp [A,B,parametersOfFin,l]
    omega
  refine ⟨A,B,C,b₀,hAB,?_,?_⟩
  · intro x hx n
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (by simpa only [B,parametersOfFin,Multiset.mem_coe] using hx)
    exact hb ⟨k+j,by omega⟩ (by simp) n
  · intro r
    have hC₁ : C.map Prod.fst = parametersOfFin aL := by
      simp only [C,parametersOfFin,Multiset.map_coe,List.map_ofFn]; rfl
    have hC₂ : C.map Prod.snd = parametersOfFin bL := by
      simp only [C,parametersOfFin,Multiset.map_coe,List.map_ofFn]; rfl
    constructor
    · rw [parametersOfFin_split (l := l) (q := p+1-l) _ (by omega), shiftedUpper, hC₁,
        shiftParameters_parametersOfFin]
      congr 1
      · congr 1
        funext j
        simp [generalizedPartialShift,aL,show (j:ℕ) < k-1 from j.isLt]
      · congr 1
        funext j
        simp only [generalizedPartialShift,aR,not_lt.mpr (show k-1 ≤ l+j by dsimp [l]; omega),
          ite_false]
    · rw [parametersOfFin_split (l := l) (q := (p-k)+1) _ (by dsimp [l]; omega),
        shiftedLower, hC₂, shiftParameters_parametersOfFin]
      congr 1
      · congr 1
        funext j
        simp [generalizedPartialShift,bL,show (j:ℕ) < k by dsimp [l] at *; omega]
      · unfold parametersOfFin
        rw [List.ofFn_succ]
        congr 1
        rw [List.cons.injEq]
        constructor
        · simp only [generalizedPartialShift, Fin.val_zero, add_zero,
            ite_eq_left (show l < k by dsimp [l]; omega)]
          rfl
        · congr 1
          funext j
          have hidx : l+(j.succ:ℕ) = k+j := by dsimp [l]; omega
          simp only [generalizedPartialShift, hidx, not_lt.mpr (show k ≤ k+j by omega),
            ite_false, bR]


end PartialLargeParameter

open PartialLargeParameter

/-- The partial large-parameter expansion to order `m` for every fixed `z` in the principal
cut plane. The unshifted lower parameters exclude nonpositive integers. -/
@[dlmf 16.11.E10]
theorem generalizedHypergeometric_partial_large_parameter_asymptotic {p : ℕ} (a : Fin (p + 1) → ℂ)
    (b : Fin p → ℂ)
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p)
    (hb : ∀ j : Fin p, k ≤ j.val → ∀ n : ℕ, b j ≠ -n)
    {z : ℂ} (hz : z ∈ cutPlane) (m : ℕ) :
    Asymptotics.IsBigO atTop
      (fun r : ℝ => generalizedHypergeometric (parametersOfFin (generalizedPartialShift a (k - 1)
          r))
        (parametersOfFin (generalizedPartialShift b k r)) z -
        ∑ n ∈ range m, generalizedHypergeometricCoeff
            (parametersOfFin (generalizedPartialShift a (k - 1) r))
          (parametersOfFin (generalizedPartialShift b k r)) n * z ^ n)
      (fun r : ℝ => 1 / r ^ m) := by
  obtain ⟨A,B,C,b₀,hAB,hB,h⟩ := partialShift_decompose a b hk hkp hb
  refine (isBigO_partial_large_parameter A B C b₀ hAB hB hz m).congr_left fun r => ?_
  rw [(h r).1,(h r).2]



end DLMF.Hypergeometric
