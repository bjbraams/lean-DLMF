/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated

/-!
# Watson's lemma on a full lifted sector

Temme, *Special Functions* (1996), Theorem 2.5, pp. 33–34.
The kernel is given on a logarithmic strip, so sectors wider than a single argument
branch are retained. The transform is an actual rotated-ray integral with a specified
ray. Exponential growth is allowed separately on each closed kernel subsector.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Asymptotics.LiftedWatson

/-- The source assumptions for a logarithmic kernel with endpoint exponent `lam`.
The argument of the original variable is the imaginary part of its logarithm.
Temme, Theorem 2.5. -/
structure IsKernel (f : ℂ → ℂ) (a : ℕ → ℂ) (lam : ℂ) (α₁ α₂ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f {v | α₁ < v.im ∧ v.im < α₂}
  expansion : ∀ β₁ β₂ : ℝ, α₁ < β₁ → β₁ ≤ β₂ → β₂ < α₂ →
    HasAsymptoticExpansion
      (comap (fun v : ℂ => v.re) atBot ⊓ 𝓟 {v : ℂ | β₁ ≤ v.im ∧ v.im ≤ β₂})
      (fun (n : ℕ) (v : ℂ) => exp ((lam - 1 + n) * v)) a f
  growth : ∀ β₁ β₂ : ℝ, α₁ < β₁ → β₁ ≤ β₂ → β₂ < α₂ →
    ∃ C : ℝ, 0 < C ∧ ∃ σ R : ℝ, ∀ v : ℂ,
      β₁ ≤ v.im → v.im ≤ β₂ → R ≤ v.re →
        ‖f v‖ ≤ C * _root_.Real.exp (σ * _root_.Real.exp v.re)

/-- The midpoint of the permissible ray-angle interval. This interval is nonempty
exactly on the full continued Laplace sector in the logarithmic argument.
Temme, Theorem 2.5. -/
@[expose] def rayAngle (α₁ α₂ : ℝ) (w : ℂ) : ℝ :=
  (max α₁ (-_root_.Real.pi / 2 - w.im) +
    min α₂ (_root_.Real.pi / 2 - w.im)) / 2

/-- The actual rotated-ray transform, on the logarithmic argument plane. The ray tangent
is included; outside the convergence domain the Bochner integral is totalized.
Temme, Theorem 2.5. -/
@[expose] def transform (f : ℂ → ℂ) (α₁ α₂ : ℝ) (w : ℂ) : ℂ :=
  let θ := rayAngle α₁ α₂ w
  exp (I * θ) * ∫ r : ℝ in Ioi 0,
    exp (-exp w * exp (I * θ) * r) * f (log (r : ℂ) + I * θ)

/-- The specified midpoint ray angle. -/
theorem rayAngle_def (α₁ α₂ : ℝ) (w : ℂ) :
    rayAngle α₁ α₂ w =
      (max α₁ (-_root_.Real.pi / 2 - w.im) +
        min α₂ (_root_.Real.pi / 2 - w.im)) / 2 := rfl

/-- The actual defining ray integral, including its tangent. -/
theorem transform_def (f : ℂ → ℂ) (α₁ α₂ : ℝ) (w : ℂ) :
    transform f α₁ α₂ w = exp (I * rayAngle α₁ α₂ w) *
      ∫ r : ℝ in Ioi 0,
        exp (-exp w * exp (I * rayAngle α₁ α₂ w) * r) *
          f (log (r : ℂ) + I * rayAngle α₁ α₂ w) := rfl

/-- The selected ray genuinely lies inside both the kernel sector and the decaying
Laplace half-plane. Temme, Theorem 2.5. -/
theorem rayAngle_mem {α₁ α₂ : ℝ} (hα : α₁ < α₂) {w : ℂ}
    (h₁ : -α₂ - _root_.Real.pi / 2 < w.im)
    (h₂ : w.im < -α₁ + _root_.Real.pi / 2) :
    α₁ < rayAngle α₁ α₂ w ∧ rayAngle α₁ α₂ w < α₂ ∧
      |w.im + rayAngle α₁ α₂ w| < _root_.Real.pi / 2 := by
  unfold rayAngle
  have hπ := _root_.Real.pi_pos
  constructor
  · have := le_max_left α₁ (-_root_.Real.pi / 2 - w.im)
    have hh : α₁ < min α₂ (_root_.Real.pi / 2 - w.im) := lt_min hα (by linarith)
    linarith
  constructor
  · have := min_le_left α₂ (_root_.Real.pi / 2 - w.im)
    have hh : max α₁ (-_root_.Real.pi / 2 - w.im) < α₂ :=
      max_lt hα (by linarith)
    linarith
  · rw [abs_lt]
    have hlo : max α₁ (-_root_.Real.pi / 2 - w.im) <
        min α₂ (_root_.Real.pi / 2 - w.im) := by
      apply max_lt
      · exact lt_min hα (by linarith)
      · exact lt_min (by linarith) (by linarith)
    have hl := le_max_right α₁ (-_root_.Real.pi / 2 - w.im)
    have hu := min_le_right α₂ (_root_.Real.pi / 2 - w.im)
    constructor <;> linarith

/-- The two-sided exponential `exp (-c |s|)` is integrable for `c > 0`. -/
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ => _root_.Real.exp (-c * |s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · have h := (exp_neg_integrableOn_Ioi 0 hc).comp_neg
    rw [neg_Ioi, neg_zero] at h
    refine ((integrableOn_Iic_iff_integrableOn_Iio).2 h).congr_fun (fun x (hx : x ≤ 0) => ?_)
      measurableSet_Iic
    simp only [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]
  · exact (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun x (hx : 0 < x) => by
      simp only [abs_of_pos hx]) measurableSet_Ioi

/-- The substitution `r = e^s` takes a rotated-ray integral to a horizontal line integral
on the logarithmic plane. -/
theorem ray_integral_eq_line_integral (f : ℂ → ℂ) (z : ℂ) (φ : ℝ) :
    exp (I * φ) * ∫ r : ℝ in Ioi 0, exp (-z * exp (I * φ) * r) * f (log (r : ℂ) + I * φ) =
      ∫ s : ℝ, exp (-z * exp (s + φ * I)) * f (s + φ * I) * exp (s + φ * I) := by
  rw [← integral_comp_exp, ← integral_const_mul]
  congr 1; ext s
  rw [Complex.real_smul, ← Complex.ofReal_log (_root_.Real.exp_pos s).le, _root_.Real.log_exp,
    Complex.ofReal_exp, Complex.exp_add, mul_comm I]
  ring_nf

/-- On a strip `|Im v| ≤ B < π/2` the factor `exp (-Z e^v)` decays like
`exp (-Z cos B e^{Re v})`. -/
theorem norm_exp_neg_mul_exp_le {Z B : ℝ} (hZ : 0 ≤ Z) (hB : B < π / 2) {v : ℂ}
    (hv : |v.im| ≤ B) :
    ‖exp (-(Z : ℂ) * exp v)‖ ≤ _root_.Real.exp (-(Z * _root_.Real.cos B) *
      _root_.Real.exp v.re) := by
  rw [Complex.norm_exp, show -(Z : ℂ) = ((-Z : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_re]
  refine _root_.Real.exp_le_exp.2 ?_
  have hcos : _root_.Real.cos B ≤ _root_.Real.cos v.im := by
    rw [← _root_.Real.cos_abs v.im]
    exact _root_.Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hv
  have := _root_.Real.exp_pos v.re
  have : Z * _root_.Real.cos B * _root_.Real.exp v.re ≤
      Z * _root_.Real.cos v.im * _root_.Real.exp v.re := by gcongr
  linarith

/-- Near `Re v = -∞` the first term of the kernel expansion bounds `f v e^v` by
`C exp (Re lam · Re v)` on a closed substrip. -/
theorem exists_norm_mul_exp_le_left {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ β₁ β₂ B : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (h₁ : α₁ < β₁) (hβ : β₁ ≤ β₂) (h₂ : β₂ < α₂)
    (hB₁ : |β₁| ≤ B) (hB₂ : |β₂| ≤ B) :
    ∃ R C : ℝ, R ≤ 0 ∧ ∀ v : ℂ, β₁ ≤ v.im → v.im ≤ β₂ → v.re ≤ R →
      ‖f v‖ * _root_.Real.exp v.re ≤ C * _root_.Real.exp (lam.re * v.re) := by
  obtain ⟨C₀, hC₀⟩ := (hf.expansion β₁ β₂ h₁ hβ h₂ 1).bound
  rw [eventually_inf_principal] at hC₀
  obtain ⟨t, ht, hsub⟩ := mem_comap.1 hC₀
  obtain ⟨R₀, hR₀⟩ := mem_atBot_sets.1 ht
  refine ⟨min R₀ 0, (‖a 0‖ + |C₀|) * _root_.Real.exp (|lam.im| * B), min_le_right _ _,
    fun v hv₁ hv₂ hvR => ?_⟩
  have h := hsub (hR₀ v.re (hvR.trans (min_le_left _ _))) ⟨hv₁, hv₂⟩
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_one, sub_add_cancel,
    smul_eq_mul] at h
  have hvB : |v.im| ≤ B := abs_le.2 ⟨by linarith [neg_abs_le β₁], by linarith [le_abs_self β₂]⟩
  have himB : -(lam.im * v.im) ≤ |lam.im| * B := by
    have := abs_mul lam.im v.im
    have := neg_abs_le (lam.im * v.im)
    have := mul_le_mul_of_nonneg_left hvB (abs_nonneg lam.im)
    linarith
  have hre0 : v.re ≤ 0 := hvR.trans (min_le_right _ _)
  have hf1 : ‖f v‖ ≤ ‖exp ((lam - 1) * v)‖ * ‖a 0‖ + |C₀| * ‖exp (lam * v)‖ := by
    have := norm_le_insert' (f v) (exp ((lam - 1) * v) * a 0)
    rw [norm_mul] at this
    have := le_abs_self C₀
    have := norm_nonneg (exp (lam * v))
    nlinarith
  have e1 : ‖exp ((lam - 1) * v)‖ * _root_.Real.exp v.re =
      _root_.Real.exp (lam.re * v.re - lam.im * v.im) := by
    rw [Complex.norm_exp, ← _root_.Real.exp_add]; congr 1; simp [Complex.mul_re]; ring
  have e2 : ‖exp (lam * v)‖ * _root_.Real.exp v.re =
      _root_.Real.exp (lam.re * v.re - lam.im * v.im + v.re) := by
    rw [Complex.norm_exp, ← _root_.Real.exp_add]; congr 1; simp [Complex.mul_re]
  have b1 : _root_.Real.exp (lam.re * v.re - lam.im * v.im) ≤
      _root_.Real.exp (|lam.im| * B) * _root_.Real.exp (lam.re * v.re) := by
    rw [← _root_.Real.exp_add]; exact _root_.Real.exp_le_exp.2 (by linarith)
  have b2 : _root_.Real.exp (lam.re * v.re - lam.im * v.im + v.re) ≤
      _root_.Real.exp (|lam.im| * B) * _root_.Real.exp (lam.re * v.re) := by
    rw [← _root_.Real.exp_add]; exact _root_.Real.exp_le_exp.2 (by linarith)
  calc ‖f v‖ * _root_.Real.exp v.re
      ≤ (‖exp ((lam - 1) * v)‖ * ‖a 0‖ + |C₀| * ‖exp (lam * v)‖) * _root_.Real.exp v.re := by
        gcongr
    _ = ‖a 0‖ * (‖exp ((lam - 1) * v)‖ * _root_.Real.exp v.re) +
        |C₀| * (‖exp (lam * v)‖ * _root_.Real.exp v.re) := by ring
    _ ≤ ‖a 0‖ * (_root_.Real.exp (|lam.im| * B) * _root_.Real.exp (lam.re * v.re)) +
        |C₀| * (_root_.Real.exp (|lam.im| * B) * _root_.Real.exp (lam.re * v.re)) := by
        rw [e1, e2]; gcongr
    _ = _ := by ring

/-- On a closed substrip, `f v e^v` damped by `exp (-Y e^{Re v})` is bounded by a two-sided
exponential in `Re v`, uniformly in large `Y`. -/
theorem exists_lifted_bound {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ β₁ β₂ : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re) (h₁ : α₁ < β₁) (hβ : β₁ ≤ β₂)
    (h₂ : β₂ < α₂) :
    ∃ K c T : ℝ, 0 < c ∧ 0 ≤ T ∧ ∀ Y : ℝ, T ≤ Y → ∀ v : ℂ, β₁ ≤ v.im → v.im ≤ β₂ →
      _root_.Real.exp (-Y * _root_.Real.exp v.re) * (‖f v‖ * _root_.Real.exp v.re) ≤
        K * _root_.Real.exp (-c * |v.re|) := by
  obtain ⟨R₁, C₁, hR₁, hleft⟩ := exists_norm_mul_exp_le_left hf h₁ hβ h₂
    (le_max_left |β₁| |β₂|) (le_max_right |β₁| |β₂|)
  obtain ⟨C₂, hC₂, σ, R₂₀, hgrowth⟩ := hf.growth β₁ β₂ h₁ hβ h₂
  set R₂ := max R₂₀ 0
  have hR₂ : 0 ≤ R₂ := le_max_right _ _
  set c := min lam.re 1
  have hc : 0 < c := lt_min hlam one_pos
  have hSc : IsCompact (Icc R₁ R₂ ×ℂ Icc β₁ β₂) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn f (Icc R₁ R₂ ×ℂ Icc β₁ β₂) :=
    hf.analytic.continuousOn.mono fun v hv => by
      rw [mem_reProdIm] at hv
      exact ⟨h₁.trans_le hv.2.1, hv.2.2.trans_lt h₂⟩
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨|C₁| + C₂ + max M 0 * _root_.Real.exp R₂ * _root_.Real.exp (c * (R₂ - R₁)), c,
    |σ| + 2, hc, by positivity, fun Y hY v hv₁ hv₂ => ?_⟩
  have hY0 : 0 ≤ Y := by linarith [abs_nonneg σ]
  have hev := _root_.Real.exp_pos v.re
  have hE1 : _root_.Real.exp (-Y * _root_.Real.exp v.re) ≤ 1 := by
    rw [_root_.Real.exp_le_one_iff]; nlinarith
  have hK1 : 0 ≤ max M 0 * _root_.Real.exp R₂ * _root_.Real.exp (c * (R₂ - R₁)) := by
    positivity
  rcases le_or_gt v.re R₁ with hl | hl
  · -- left end
    have h := hleft v hv₁ hv₂ hl
    have hre : lam.re * v.re ≤ -c * |v.re| := by
      rw [abs_of_nonpos (hl.trans hR₁)]
      have := min_le_left lam.re 1
      nlinarith [hl.trans hR₁]
    calc _ ≤ 1 * (|C₁| * _root_.Real.exp (-c * |v.re|)) :=
          mul_le_mul hE1 (h.trans (mul_le_mul (le_abs_self _)
            (_root_.Real.exp_le_exp.2 hre) (_root_.Real.exp_pos _).le (abs_nonneg _)))
            (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; gcongr; linarith
  rcases le_or_gt R₂ v.re with hr | hr
  · -- right end
    have h := hgrowth v hv₁ hv₂ ((le_max_left _ _).trans hr)
    have hre0 : 0 ≤ v.re := hR₂.trans hr
    have hexp1 := _root_.Real.add_one_le_exp v.re
    have hkey : -Y * _root_.Real.exp v.re + σ * _root_.Real.exp v.re + v.re ≤
        -c * |v.re| := by
      rw [abs_of_nonneg hre0]
      have := min_le_right lam.re 1
      have := le_abs_self σ
      have := mul_le_mul_of_nonneg_right hY hev.le
      nlinarith
    calc _ ≤ _root_.Real.exp (-Y * _root_.Real.exp v.re) *
            (C₂ * _root_.Real.exp (σ * _root_.Real.exp v.re) * _root_.Real.exp v.re) := by
          gcongr
      _ = C₂ * _root_.Real.exp (-Y * _root_.Real.exp v.re +
            σ * _root_.Real.exp v.re + v.re) := by
          rw [_root_.Real.exp_add, _root_.Real.exp_add]; ring
      _ ≤ C₂ * _root_.Real.exp (-c * |v.re|) := by gcongr
      _ ≤ _ := by gcongr; linarith [abs_nonneg C₁]
  · -- middle
    have hmem : v ∈ Icc R₁ R₂ ×ℂ Icc β₁ β₂ := by
      rw [mem_reProdIm]; exact ⟨⟨hl.le, hr.le⟩, hv₁, hv₂⟩
    have h := (hM v hmem).trans (le_max_left M 0)
    have habs : |v.re| ≤ R₂ - R₁ := abs_le.2 ⟨by linarith, by linarith⟩
    have h1 : 1 ≤ _root_.Real.exp (c * (R₂ - R₁)) * _root_.Real.exp (-c * |v.re|) := by
      rw [← _root_.Real.exp_add, _root_.Real.one_le_exp_iff]; nlinarith
    calc _ ≤ 1 * (max M 0 * _root_.Real.exp R₂) := by
          gcongr
      _ ≤ max M 0 * _root_.Real.exp R₂ *
            (_root_.Real.exp (c * (R₂ - R₁)) * _root_.Real.exp (-c * |v.re|)) := by
          rw [one_mul]; exact le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := by
          rw [← mul_assoc]; gcongr
          linarith [abs_nonneg C₁]

/-- On a closed substrip, for `Re w` large and `|Im w + Im v| ≤ B < π/2`, the lifted integrand
`exp (-e^w e^v) f(v) e^v` is bounded by a two-sided exponential in `Re v`, uniformly in `w`. -/
theorem exists_norm_lifted_le {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ β₁ β₂ B : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re) (h₁ : α₁ < β₁) (hβ : β₁ ≤ β₂)
    (h₂ : β₂ < α₂) (hB : 0 ≤ B) (hBπ : B < π / 2) :
    ∃ K c T : ℝ, 0 < c ∧ ∀ w v : ℂ, T ≤ w.re → β₁ ≤ v.im → v.im ≤ β₂ →
      |w.im + v.im| ≤ B →
      ‖exp (-exp w * exp v) * f v * exp v‖ ≤ K * _root_.Real.exp (-c * |v.re|) := by
  obtain ⟨K, c, T, hc, hT, hb⟩ := exists_lifted_bound hf hlam h₁ hβ h₂
  set κ := _root_.Real.cos B
  have hκ : 0 < κ := _root_.Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hBπ⟩
  refine ⟨K, c, _root_.Real.log ((T + 1) / κ), hc, fun w v hw hv₁ hv₂ hwv => ?_⟩
  have hY : T ≤ κ * _root_.Real.exp w.re := by
    have := (_root_.Real.log_le_iff_le_exp (by positivity)).1 hw
    rw [div_le_iff₀ hκ] at this
    linarith
  have hE := norm_exp_neg_mul_exp_le zero_le_one hBπ (v := w + v) (by simpa using hwv)
  rw [one_mul, ofReal_one, neg_one_mul, add_re, _root_.Real.exp_add] at hE
  rw [norm_mul, norm_mul, Complex.norm_exp v, neg_mul, ← Complex.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_right hE (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (hb _ hY v hv₁ hv₂)
  rw [show -κ * (_root_.Real.exp w.re * _root_.Real.exp v.re) =
    -(κ * _root_.Real.exp w.re) * _root_.Real.exp v.re by ring]

/-- Cauchy's theorem on a horizontal strip: for a function holomorphic on the closed strip and
dominated by `K exp (-c |Re v|)`, the integrals along the two boundary lines agree. -/
theorem integral_line_eq_of_strip {g : ℂ → ℂ} {φ₁ φ₂ K c : ℝ} (hc : 0 < c)
    (hd : DifferentiableOn ℂ g (univ ×ℂ [[φ₁, φ₂]]))
    (hb : ∀ v : ℂ, v.im ∈ [[φ₁, φ₂]] → ‖g v‖ ≤ K * _root_.Real.exp (-c * |v.re|)) :
    ∫ s : ℝ, g (s + φ₁ * I) = ∫ s : ℝ, g (s + φ₂ * I) := by
  have hmem : ∀ φ ∈ [[φ₁, φ₂]], ∀ s : ℝ, (s : ℂ) + φ * I ∈ univ ×ℂ [[φ₁, φ₂]] :=
    fun φ hφ s => by rw [mem_reProdIm]; simpa using hφ
  have hint : ∀ φ ∈ [[φ₁, φ₂]], Integrable (fun s : ℝ => g (s + φ * I)) := fun φ hφ =>
    Integrable.mono' ((integrable_exp_neg_mul_abs hc).const_mul K)
      (hd.continuousOn.comp_continuous (by fun_prop) (hmem φ hφ)).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa using hb (s + φ * I) (by simpa using hφ))
  have hexp : Tendsto (fun A : ℝ => K * _root_.Real.exp (-c * |A|) * |φ₂ - φ₁|) atTop (𝓝 0) := by
    have h : Tendsto (fun A : ℝ => -c * |A|) atTop atBot :=
      (tendsto_abs_atTop_atTop.comp tendsto_id).const_mul_atTop_of_neg (by linarith)
    simpa using ((_root_.Real.tendsto_exp_atBot.comp h).const_mul K).mul_const |φ₂ - φ₁|
  have hvert : ∀ σ : ℝ → ℝ, (∀ A, |σ A| = |A|) →
      Tendsto (fun A : ℝ => ∫ y in φ₁..φ₂, g ((σ A : ℝ) + y * I)) atTop (𝓝 0) := fun σ hσ =>
    squeeze_zero_norm (fun A => intervalIntegral.norm_integral_le_of_norm_le_const
      fun y hy => by
        have := hb ((σ A : ℝ) + y * I) (by simpa using uIoc_subset_uIcc hy)
        simpa [hσ A] using this) hexp
  have hlim := ((((intervalIntegral_tendsto_integral (hint φ₁ left_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id).sub (intervalIntegral_tendsto_integral
      (hint φ₂ right_mem_uIcc) tendsto_neg_atTop_atBot tendsto_id)).add
      ((hvert id fun _ => rfl).const_smul I)).sub
      ((hvert (fun A => -A) fun A => abs_neg A).const_smul I))
  have h0 : ∀ A : ℝ, (∫ x in -A..id A, g (x + φ₁ * I)) - (∫ x in -A..id A, g (x + φ₂ * I)) +
      I • (∫ y in φ₁..φ₂, g ((id A : ℝ) + y * I)) -
      I • (∫ y in φ₁..φ₂, g ((-A : ℝ) + y * I)) = 0 := fun A => by
    have := integral_boundary_rect_eq_zero_of_differentiableOn g ⟨-A, φ₁⟩ ⟨A, φ₂⟩
      (hd.mono fun v hv => by rw [mem_reProdIm] at hv ⊢; exact ⟨trivial, hv.2⟩)
    simpa using this
  simp only [h0, smul_zero, add_zero, sub_zero] at hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Ray integrals at two admissible angles agree: Cauchy's theorem on the logarithmic plane,
uniformly for `Re w` large. -/
theorem exists_ray_integral_eq {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ γ₁ γ₂ B : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re) (h₁ : α₁ < γ₁) (hγ : γ₁ ≤ γ₂)
    (h₂ : γ₂ < α₂) (hB : 0 ≤ B) (hBπ : B < π / 2) :
    ∃ T : ℝ, ∀ w : ℂ, T ≤ w.re → ∀ φ₁ φ₂ : ℝ, φ₁ ∈ Icc γ₁ γ₂ → φ₂ ∈ Icc γ₁ γ₂ →
      |w.im + φ₁| ≤ B → |w.im + φ₂| ≤ B →
      exp (I * φ₁) * ∫ r : ℝ in Ioi 0, exp (-exp w * exp (I * φ₁) * r) *
          f (log (r : ℂ) + I * φ₁) =
        exp (I * φ₂) * ∫ r : ℝ in Ioi 0, exp (-exp w * exp (I * φ₂) * r) *
          f (log (r : ℂ) + I * φ₂) := by
  obtain ⟨K, c, T, hc, hb⟩ := exists_norm_lifted_le hf hlam h₁ hγ h₂ hB hBπ
  refine ⟨T, fun w hw φ₁ φ₂ hφ₁ hφ₂ hB₁ hB₂ => ?_⟩
  rw [ray_integral_eq_line_integral, ray_integral_eq_line_integral]
  have hsub : [[φ₁, φ₂]] ⊆ Icc γ₁ γ₂ := uIcc_subset_Icc hφ₁ hφ₂
  have hsubB : [[φ₁, φ₂]] ⊆ Icc (-B - w.im) (B - w.im) := by
    rw [abs_le] at hB₁ hB₂
    exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  refine integral_line_eq_of_strip (g := fun v => exp (-exp w * exp v) * f v * exp v) hc ?_
    fun v hv => hb w v hw (hsub hv).1 (hsub hv).2
      (abs_le.2 ⟨by linarith [(hsubB hv).1], by linarith [(hsubB hv).2]⟩)
  have hfd : DifferentiableOn ℂ f (univ ×ℂ [[φ₁, φ₂]]) :=
    hf.analytic.differentiableOn.mono fun v hv => by
      rw [mem_reProdIm] at hv
      exact ⟨h₁.trans_le (hsub hv.2).1, (hsub hv.2).2.trans_lt h₂⟩
  exact ((Differentiable.differentiableOn (by fun_prop)).mul hfd).mul
    (Differentiable.differentiableOn (by fun_prop))

/-- Quantitative position of the midpoint ray angle: if the admissible interval at `w` has
length at least `g`, the midpoint keeps distance `g / 2` from its ends. -/
theorem rayAngle_bounds {α₁ α₂ g : ℝ} {w : ℂ}
    (hg : g ≤ min α₂ (π / 2 - w.im) - max α₁ (-π / 2 - w.im)) :
    α₁ + g / 2 ≤ rayAngle α₁ α₂ w ∧ rayAngle α₁ α₂ w ≤ α₂ - g / 2 ∧
      |w.im + rayAngle α₁ α₂ w| ≤ π / 2 - g / 2 := by
  rw [rayAngle_def]
  have h1 := le_max_left α₁ (-π / 2 - w.im)
  have h2 := le_max_right α₁ (-π / 2 - w.im)
  have h3 := min_le_left α₂ (π / 2 - w.im)
  have h4 := min_le_right α₂ (π / 2 - w.im)
  refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The kernel on a fixed ray, `r ↦ f (log r + iθ)`, has the expansion in powers
`r^(n + lam - 1)` with coefficients `e^{iθ(lam - 1 + n)} aₙ`. -/
theorem isBigO_ray_sub_sum {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ θ : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hθ₁ : α₁ < θ) (hθ₂ : θ < α₂) (N : ℕ) :
    (fun r : ℝ => f (log (r : ℂ) + I * θ) - ∑ n ∈ Finset.range N,
      ((r : ℂ) ^ ((n : ℂ) + lam - 1)) • (exp (I * θ * (lam - 1 + n)) * a n))
      =O[𝓝[>] 0] fun r => r ^ ((N : ℝ) + lam.re - 1) := by
  have hE := hf.expansion θ θ hθ₁ le_rfl hθ₂ N
  have ht : Tendsto (fun r : ℝ => log (r : ℂ) + I * θ) (𝓝[>] 0)
      (comap (fun v : ℂ => v.re) atBot ⊓ 𝓟 {v : ℂ | θ ≤ v.im ∧ v.im ≤ θ}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · refine (_root_.Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [Complex.log_re, abs_of_pos hr]
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [Complex.log_im, Complex.arg_ofReal_of_nonneg hr.le]
  refine ((hE.comp_tendsto ht).congr' ?_ EventuallyEq.rfl).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_eq_mul, smul_eq_mul, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'),
      ← mul_assoc, ← Complex.exp_add]
    ring_nf
  · refine IsBigO.of_bound (_root_.Real.exp (-(lam.im * θ))) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply, Complex.norm_exp]
    rw [Real.norm_of_nonneg (_root_.Real.rpow_nonneg hr.le _), _root_.Real.rpow_def_of_pos hr,
      ← _root_.Real.exp_add]
    refine le_of_eq (congrArg _ ?_)
    simp [Complex.mul_re, Complex.log_re, Complex.log_im, abs_of_pos hr,
      Complex.arg_ofReal_of_nonneg hr.le]
    ring

/-- On admissible rays the kernel has a common exponential type: `e^{-T r} f (log r + iθ)` is
integrable on `(0, ∞)` for one `T` and all angles `θ` of a closed subinterval. -/
theorem exists_integrableOn_ray {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ γ₁ γ₂ : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re) (h₁ : α₁ < γ₁) (hγ : γ₁ ≤ γ₂)
    (h₂ : γ₂ < α₂) :
    ∃ T : ℝ, ∀ θ ∈ Icc γ₁ γ₂, IntegrableOn
      (fun r : ℝ => _root_.Real.exp (-T * r) • f (log (r : ℂ) + I * θ)) (Ioi 0) := by
  obtain ⟨K, c, T, hc, -, hb⟩ := exists_lifted_bound hf hlam h₁ hγ h₂
  refine ⟨T, fun θ hθ => ?_⟩
  have hθ₁ : α₁ < θ := h₁.trans_le hθ.1
  have hθ₂ : θ < α₂ := hθ.2.trans_lt h₂
  rw [← integrable_comp_exp]
  have heq : (fun s : ℝ => _root_.Real.exp s • (_root_.Real.exp (-T * _root_.Real.exp s) •
      f (log ((_root_.Real.exp s : ℝ) : ℂ) + I * θ))) = fun s : ℝ =>
      _root_.Real.exp s • (_root_.Real.exp (-T * _root_.Real.exp s) • f (s + θ * I)) := by
    ext s
    rw [← Complex.ofReal_log (_root_.Real.exp_pos s).le, _root_.Real.log_exp, mul_comm I]
  rw [heq]
  have hcont : Continuous fun s : ℝ => f (s + θ * I) :=
    hf.analytic.continuousOn.comp_continuous (by fun_prop) fun s => by simp [hθ₁, hθ₂]
  refine Integrable.mono' ((integrable_exp_neg_mul_abs hc).const_mul K)
    (((by fun_prop : Continuous fun s : ℝ => _root_.Real.exp s).smul
      ((by fun_prop : Continuous fun s : ℝ => _root_.Real.exp (-T * _root_.Real.exp s)).smul
        hcont)).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  have h := hb T le_rfl (s + θ * I) (by simpa using hθ.1) (by simpa using hθ.2)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (_root_.Real.exp_pos _).le,
    Real.norm_of_nonneg (_root_.Real.exp_pos _).le]
  linarith

/-- Watson's lemma on a fixed admissible ray, in the sector variable `z`. -/
theorem hasAsymptoticExpansion_ray {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {α₁ α₂ θ δ : ℝ}
    (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re) (hθ₁ : α₁ < θ) (hθ₂ : θ < α₂)
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re})
      (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + lam)))
      (fun n => Gamma ((n : ℂ) + lam) • (exp (I * θ * (lam - 1 + n)) * a n))
      (fun z => ∫ r : ℝ in Ioi 0, exp (-(z * r)) • f (log (r : ℂ) + I * θ)) := by
  obtain ⟨T, hT⟩ := exists_integrableOn_ray hf hlam hθ₁ le_rfl hθ₂
  exact hasAsymptoticExpansion_integral_cexp_smul_sector hlam hδ (hT θ ⟨le_rfl, le_rfl⟩)
    (isBigO_ray_sub_sum hf hθ₁ hθ₂)

/-- Powers of the sector variable `z = e^w e^{iθ}` on the principal branch. -/
theorem exp_mul_exp_cpow {w : ℂ} {θ : ℝ} (h : |w.im + θ| < π) (s : ℂ) :
    (exp w * exp (I * θ)) ^ s = exp ((w + I * θ) * s) := by
  rw [← Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp]
  · simp only [add_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    linarith [(abs_lt.1 h).1]
  · simp only [add_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    linarith [(abs_lt.1 h).2]

/-- The sector variable `z = e^w e^{iθ}` tends to infinity in the sector `cos B · |z| ≤ Re z`
when `|Im w + θ| ≤ B`. -/
theorem tendsto_exp_mul_exp_sector {y₁ y₂ θ B : ℝ} (hBπ : B < π / 2)
    (hB : ∀ y ∈ Icc y₁ y₂, |y + θ| ≤ B) :
    Tendsto (fun w : ℂ => exp w * exp (I * θ))
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂})
      (comap (fun z : ℂ => ‖z‖) atTop ⊓
        𝓟 {z : ℂ | _root_.Real.cos B * ‖z‖ ≤ z.re}) := by
  have hn : ∀ w : ℂ, ‖exp w * exp (I * θ)‖ = _root_.Real.exp w.re := fun w => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]; simp
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · simp only [Function.comp_def, hn]
    exact _root_.Real.tendsto_exp_atTop.comp (tendsto_comap.mono_left inf_le_left)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    simp only [hn]
    rw [← Complex.exp_add, Complex.exp_re]
    have h := hB w.im hw
    have hcos : _root_.Real.cos B ≤ _root_.Real.cos (w.im + θ) := by
      rw [← _root_.Real.cos_abs (w.im + θ)]
      exact _root_.Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) h
    simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, add_im, mul_im, one_mul, zero_add]
    have := mul_le_mul_of_nonneg_left hcos (_root_.Real.exp_pos w.re).le
    linarith

/-- The lifted-sector expansion on a horizontal piece of the `w`-strip on which one fixed
ray angle `θ` and the midpoint angles are all admissible with margin. -/
theorem hasAsymptoticExpansion_transform_piece {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {α₁ α₂ γ₁ γ₂ B y₁ y₂ θ : ℝ} (hf : IsKernel f a lam α₁ α₂) (hlam : 0 < lam.re)
    (h₁ : α₁ < γ₁) (hγ : γ₁ ≤ γ₂) (h₂ : γ₂ < α₂) (hB : 0 ≤ B) (hBπ : B < π / 2)
    (hθ : θ ∈ Icc γ₁ γ₂) (hθB : ∀ y ∈ Icc y₁ y₂, |y + θ| ≤ B)
    (hmid : ∀ w : ℂ, w.im ∈ Icc y₁ y₂ →
      rayAngle α₁ α₂ w ∈ Icc γ₁ γ₂ ∧ |w.im + rayAngle α₁ α₂ w| ≤ B) :
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂})
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + lam) * w))
      (fun n => a n * Gamma (n + lam)) (transform f α₁ α₂) := by
  obtain ⟨T, hrot⟩ := exists_ray_integral_eq hf hlam h₁ hγ h₂ hB hBπ
  have hκ : 0 < _root_.Real.cos B := _root_.Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hBπ⟩
  have hG := hasAsymptoticExpansion_ray hf hlam (h₁.trans_le hθ.1) (hθ.2.trans_lt h₂) hκ
  have hz := tendsto_exp_mul_exp_sector hBπ hθB
  have hπ : B < π := by linarith [Real.pi_pos]
  intro N
  have hev : ∀ᶠ w in comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂},
      T ≤ w.re ∧ w.im ∈ Icc y₁ y₂ :=
    (((tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop T))).and
      (mem_inf_of_right (mem_principal_self _))
  have h1 := ((hG N).comp_tendsto hz).const_mul_left (exp (I * θ))
  have hg : ((fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + lam))) N ∘
      fun w => exp w * exp (I * θ)) =ᶠ[comap (fun w : ℂ => w.re) atTop ⊓
        𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂}]
      fun w => exp (-((N : ℂ) + lam) * w) * exp (-(I * θ) * ((N : ℂ) + lam)) := by
    filter_upwards [hev] with w hw'
    rw [Function.comp_apply, exp_mul_exp_cpow ((hθB _ hw'.2).trans_lt hπ), ← Complex.exp_add]
    congr 1; ring
  refine (h1.congr' ?_ hg).trans ?_
  · filter_upwards [hev] with w hw'
    obtain ⟨hw, hwP⟩ := hw'
    have hc : |w.im + θ| < π := (hθB _ hwP).trans_lt hπ
    simp only [Function.comp_apply, Finset.mul_sum, mul_sub]
    congr 1
    · rw [transform_def, hrot w hw _ _ (hmid w hwP).1 hθ (hmid w hwP).2 (hθB _ hwP)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp only [smul_eq_mul, mul_assoc, neg_mul]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [exp_mul_exp_cpow hc, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have e : exp (I * θ) * (exp ((w + I * θ) * -((n : ℂ) + lam)) *
          (Gamma ((n : ℂ) + lam) * (exp (I * θ * (lam - 1 + n)) * a n))) =
          exp (I * θ + (w + I * θ) * -((n : ℂ) + lam) + I * θ * (lam - 1 + n)) *
            (a n * Gamma ((n : ℂ) + lam)) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
      rw [e]; congr 2; ring
  · exact IsBigO.of_bound ‖exp (-(I * θ) * ((N : ℂ) + lam))‖
      (Eventually.of_forall fun w => by rw [norm_mul, mul_comm])

/-- Expansions on two adjacent horizontal pieces of the `w`-strip combine. -/
theorem hasAsymptoticExpansion_strip_union {F : ℂ → ℂ} {φ : ℕ → ℂ → ℂ} {c : ℕ → ℂ}
    {y₁ m y₂ : ℝ}
    (h₁ : HasAsymptoticExpansion
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ m}) φ c F)
    (h₂ : HasAsymptoticExpansion
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | m ≤ w.im ∧ w.im ≤ y₂}) φ c F) :
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂}) φ c F := by
  intro N
  refine ((h₁ N).sup (h₂ N)).mono ?_
  rw [← inf_sup_left, sup_principal]
  refine inf_le_inf_left _ (principal_mono.2 fun w hw => ?_)
  rcases le_total w.im m with h | h
  · exact Or.inl ⟨hw.1, h⟩
  · exact Or.inr ⟨h, hw.2⟩

/-- A ray integrand whose lifted form is dominated by a two-sided exponential is integrable. -/
theorem integrableOn_ray_of_le {f : ℂ → ℂ} {w : ℂ} {φ K c : ℝ} (hc : 0 < c)
    (hfc : Continuous fun s : ℝ => f (s + φ * I))
    (hb : ∀ s : ℝ, ‖exp (-exp w * exp (s + φ * I)) * f (s + φ * I) * exp (s + φ * I)‖ ≤
      K * _root_.Real.exp (-c * |s|)) :
    IntegrableOn (fun r : ℝ => exp (-exp w * exp (I * φ) * r) * f (log (r : ℂ) + I * φ))
      (Ioi 0) := by
  rw [← integrable_comp_exp]
  have hE : ∀ s : ℝ, exp (s + φ * I) = exp (I * φ) * ((_root_.Real.exp s : ℝ) : ℂ) := fun s => by
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm I, mul_comm]
  have heq : (fun s : ℝ => _root_.Real.exp s • (exp (-exp w * exp (I * φ) *
      ((_root_.Real.exp s : ℝ) : ℂ)) * f (log ((_root_.Real.exp s : ℝ) : ℂ) + I * φ))) =
      fun s : ℝ => _root_.Real.exp s • (exp (-exp w * exp (s + φ * I)) * f (s + φ * I)) := by
    ext s
    rw [← Complex.ofReal_log (_root_.Real.exp_pos s).le, _root_.Real.log_exp, hE s]
    ring_nf
  rw [heq]
  refine Integrable.mono' ((integrable_exp_neg_mul_abs hc).const_mul K)
    (((by fun_prop : Continuous fun s : ℝ => _root_.Real.exp s).smul
      ((by fun_prop : Continuous fun s : ℝ => exp (-exp w * exp (s + φ * I))).mul
        hfc)).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  refine le_of_eq_of_le ?_ (hb s)
  rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_exp (s + φ * I),
    Real.norm_of_nonneg (_root_.Real.exp_pos _).le]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  ring

/-- On each closed continued subsector the chosen ray integrals are absolutely
convergent and define an analytic continuation sufficiently far from the origin.
Temme, Theorem 2.5. -/
theorem exists_analyticOnNhd_transform {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : α₁ < 0) (hα₂ : 0 < α₂)
    (hlam : 0 < lam.re) (hf : IsKernel f a lam α₁ α₂)
    (hβ₁ : -α₂ - _root_.Real.pi / 2 < β₁) (hβ : β₁ ≤ β₂)
    (hβ₂ : β₂ < -α₁ + _root_.Real.pi / 2) :
    ∃ R : ℝ, AnalyticOnNhd ℂ (transform f α₁ α₂)
      {w | R < w.re ∧ β₁ ≤ w.im ∧ w.im ≤ β₂} ∧
      ∀ w : ℂ, R < w.re → β₁ ≤ w.im → w.im ≤ β₂ →
        IntegrableOn (fun r : ℝ =>
          exp (-exp w * exp (I * rayAngle α₁ α₂ w) * r) *
            f (log (r : ℂ) + I * rayAngle α₁ α₂ w)) (Ioi 0) := by
  clear hβ
  have hπ := Real.pi_pos
  set ε := min (β₁ - (-α₂ - π / 2)) (-α₁ + π / 2 - β₂) / 2
  have hε1 : ε ≤ (β₁ - (-α₂ - π / 2)) / 2 := by simp only [ε]; gcongr; exact min_le_left _ _
  have hε2 : ε ≤ (-α₁ + π / 2 - β₂) / 2 := by simp only [ε]; gcongr; exact min_le_right _ _
  have hε : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
  set g := min (α₂ - α₁) (min (α₂ + π / 2 + (β₁ - ε)) (min (π / 2 - (β₂ + ε) - α₁) π))
  have hg1 : g ≤ α₂ - α₁ := min_le_left _ _
  have hg2 : g ≤ α₂ + π / 2 + (β₁ - ε) := (min_le_right _ _).trans (min_le_left _ _)
  have hg3 : g ≤ π / 2 - (β₂ + ε) - α₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg4 : g ≤ π := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg : 0 < g := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) hπ))
  have hadm : ∀ w : ℂ, w.im ∈ Icc (β₁ - ε) (β₂ + ε) →
      rayAngle α₁ α₂ w ∈ Icc (α₁ + g / 4) (α₂ - g / 4) ∧
        |w.im + rayAngle α₁ α₂ w| ≤ π / 2 - g / 2 := fun w hw => by
    have hA : max α₁ (-π / 2 - w.im) ≤ α₂ - g := max_le (by linarith) (by linarith [hw.1])
    have hB : max α₁ (-π / 2 - w.im) ≤ π / 2 - w.im - g :=
      max_le (by linarith [hw.2]) (by linarith)
    obtain ⟨h1, h2, h3⟩ := rayAngle_bounds (α₁ := α₁) (α₂ := α₂) (g := g) (w := w) (by
      rw [le_sub_iff_add_le]; exact le_min (by linarith) (by linarith))
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have h₁ : α₁ < α₁ + g / 4 := by linarith
  have hγ : α₁ + g / 4 ≤ α₂ - g / 4 := by linarith
  have h₂ : α₂ - g / 4 < α₂ := by linarith
  have hB0 : 0 ≤ π / 2 - g / 4 := by linarith
  have hBπ : π / 2 - g / 4 < π / 2 := by linarith
  have hκ : 0 < _root_.Real.cos (π / 2 - g / 4) := _root_.Real.cos_pos_of_mem_Ioo
    ⟨by linarith, hBπ⟩
  obtain ⟨T₁, hrot⟩ := exists_ray_integral_eq hf hlam h₁ hγ h₂ hB0 hBπ
  obtain ⟨K, c, T₂, hc, hbd⟩ := exists_norm_lifted_le hf hlam h₁ hγ h₂ hB0 hBπ
  obtain ⟨T₃, hint⟩ := exists_integrableOn_ray hf hlam h₁ hγ h₂
  set R := max (max T₁ T₂) (_root_.Real.log ((|T₃| + 1) / _root_.Real.cos (π / 2 - g / 4)))
  have hR1 : T₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : T₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : _root_.Real.log ((|T₃| + 1) / _root_.Real.cos (π / 2 - g / 4)) ≤ R :=
    le_max_right _ _
  refine ⟨R, fun w₀ hw₀ => ?_, fun w hw hw₁ hw₂ => ?_⟩
  · obtain ⟨hθ, hθB⟩ := hadm w₀ ⟨by linarith [hw₀.2.1], by linarith [hw₀.2.2]⟩
    set θ := rayAngle α₁ α₂ w₀
    set δ := min ε (g / 8)
    have hδ : 0 < δ := lt_min hε (by linarith)
    set U := {w : ℂ | R < w.re ∧ |w.im - w₀.im| < δ}
    have hU : IsOpen U := IsOpen.inter (s := {w : ℂ | R < w.re})
      (t := {w : ℂ | |w.im - w₀.im| < δ}) (isOpen_lt continuous_const continuous_re)
      (isOpen_lt (by fun_prop) continuous_const)
    have hw₀U : w₀ ∈ U := ⟨hw₀.1, by simpa using hδ⟩
    have hUim : ∀ w ∈ U, w.im ∈ Icc (β₁ - ε) (β₂ + ε) ∧ |w.im + θ| ≤ π / 2 - g / 4 := by
      intro w hw
      have h := abs_lt.1 hw.2
      have hδ1 : δ ≤ ε := min_le_left _ _
      have hδ2 : δ ≤ g / 8 := min_le_right _ _
      have hθB' := abs_le.1 hθB
      exact ⟨⟨by linarith [hw₀.2.1], by linarith [hw₀.2.2]⟩,
        abs_le.2 ⟨by linarith, by linarith⟩⟩
    have hmaps : MapsTo (fun w : ℂ => exp w * exp (I * θ)) U {z : ℂ | T₃ < z.re} := by
      intro w hw
      have hcos : _root_.Real.cos (π / 2 - g / 4) ≤ _root_.Real.cos (w.im + θ) := by
        rw [← _root_.Real.cos_abs (w.im + θ)]
        exact _root_.Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (hUim w hw).2
      have hexp : |T₃| + 1 < _root_.Real.exp w.re * _root_.Real.cos (π / 2 - g / 4) := by
        rw [← div_lt_iff₀ hκ, ← _root_.Real.log_lt_iff_lt_exp (by positivity)]
        exact hR3.trans_lt hw.1
      simp only [mem_ofPred_eq]
      rw [← Complex.exp_add, Complex.exp_re]
      simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, add_zero, add_im, mul_im, one_mul, zero_add]
      have := mul_le_mul_of_nonneg_left hcos (_root_.Real.exp_pos w.re).le
      linarith [le_abs_self T₃]
    have hd : DifferentiableOn ℂ (fun w : ℂ => exp (I * θ) *
        ∫ r : ℝ in Ioi 0, exp (-((exp w * exp (I * θ)) * r)) • f (log (r : ℂ) + I * θ)) U :=
      (differentiableOn_const _).mul ((differentiableOn_integral_cexp_neg_mul_smul
        (hint θ hθ)).comp (Differentiable.differentiableOn (by fun_prop)) hmaps)
    refine (hd.congr fun w hw => ?_).analyticAt (hU.mem_nhds hw₀U)
    obtain ⟨hwS, hwB⟩ := hUim w hw
    obtain ⟨hθw, hθwB⟩ := hadm w hwS
    rw [transform_def, hrot w (hR1.trans hw.1.le) _ _ hθw hθ (hθwB.trans (by linarith)) hwB]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [smul_eq_mul, mul_assoc, neg_mul]
  · obtain ⟨hθ, hθB⟩ := hadm w ⟨by linarith, by linarith⟩
    have hfc : Continuous fun s : ℝ => f (s + rayAngle α₁ α₂ w * I) :=
      hf.analytic.continuousOn.comp_continuous (by fun_prop) fun s => by
        simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add]
        exact ⟨h₁.trans_le hθ.1, hθ.2.trans_lt h₂⟩
    refine integrableOn_ray_of_le (K := K) hc hfc fun s => ?_
    have h := hbd w (s + rayAngle α₁ α₂ w * I) (hR2.trans hw.le) (by simpa using hθ.1)
      (by simpa using hθ.2) (by simpa using hθB.trans (by linarith))
    simpa using h

/-- The continuation agrees with the original positive-ray Laplace integral when
its positive real argument is sufficiently large.
Temme, Theorem 2.5. -/
theorem exists_transform_ofReal {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {α₁ α₂ : ℝ} (hα₁ : α₁ < 0) (hα₂ : 0 < α₂)
    (hlam : 0 < lam.re) (hf : IsKernel f a lam α₁ α₂) :
    ∃ R : ℝ, ∀ u : ℝ, R < u →
      transform f α₁ α₂ u =
        ∫ r : ℝ in Ioi 0, exp (-exp (u : ℂ) * r) * f (log (r : ℂ)) := by
  set θ := rayAngle α₁ α₂ 0
  have hπ := Real.pi_pos
  obtain ⟨hθ₁, hθ₂, hθπ⟩ := rayAngle_mem (hα₁.trans hα₂) (w := 0)
    (by simp only [zero_im]; linarith) (by simp only [zero_im]; linarith)
  simp only [zero_im, zero_add] at hθπ
  have hθu : ∀ u : ℝ, rayAngle α₁ α₂ (u : ℂ) = θ := fun _ => by
    simp only [θ, rayAngle_def, ofReal_im, zero_im]
  obtain ⟨K, c, T, hc, hbound⟩ := exists_norm_lifted_le hf hlam (lt_min hα₁ hθ₁)
    min_le_max (max_lt hα₂ hθ₂) (abs_nonneg θ) hθπ
  refine ⟨T, fun u hu => ?_⟩
  have hR : ∫ r : ℝ in Ioi 0, exp (-exp (u : ℂ) * r) * f (log (r : ℂ)) =
      exp (I * ((0 : ℝ) : ℂ)) * ∫ r : ℝ in Ioi 0, exp (-exp (u : ℂ) * exp (I * ((0 : ℝ) : ℂ)) *
        r) * f (log (r : ℂ) + I * ((0 : ℝ) : ℂ)) := by
    simp
  rw [transform_def, hθu u, hR, ray_integral_eq_line_integral, ray_integral_eq_line_integral]
  symm
  refine integral_line_eq_of_strip (g := fun v => exp (-exp (u : ℂ) * exp v) * f v * exp v) hc ?_
    fun v hv => hbound _ v (by simpa using hu.le) hv.1 hv.2 (by
      rw [ofReal_im, zero_add, abs_le]
      exact ⟨le_trans (by simp [neg_abs_le, abs_nonneg]) hv.1,
        hv.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩)
  have hfd : DifferentiableOn ℂ f (univ ×ℂ [[0, θ]]) :=
    hf.analytic.differentiableOn.mono fun v hv => by
      rw [mem_reProdIm] at hv
      exact ⟨(lt_min hα₁ hθ₁).trans_le hv.2.1, hv.2.2.trans_lt (max_lt hα₂ hθ₂)⟩
  exact ((Differentiable.differentiableOn (by fun_prop)).mul hfd).mul
    (Differentiable.differentiableOn (by fun_prop))


/-- The full lifted-sector Watson expansion under analytic-sector and exponential-growth
hypotheses. The expansion uses the same powers continued from the positive ray.
Temme, Theorem 2.5. -/
theorem hasAsymptoticExpansion_transform {f : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : α₁ < 0) (hα₂ : 0 < α₂)
    (hlam : 0 < lam.re) (hf : IsKernel f a lam α₁ α₂)
    (hβ₁ : -α₂ - _root_.Real.pi / 2 < β₁) (hβ : β₁ ≤ β₂)
    (hβ₂ : β₂ < -α₁ + _root_.Real.pi / 2) :
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | β₁ ≤ w.im ∧ w.im ≤ β₂})
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + lam) * w))
      (fun n => a n * Gamma (n + lam)) (transform f α₁ α₂) := by
  have hπ := Real.pi_pos
  set g := min (α₂ - α₁) (min (α₂ + π / 2 + β₁) (min (π / 2 - β₂ - α₁) π))
  have hg1 : g ≤ α₂ - α₁ := min_le_left _ _
  have hg2 : g ≤ α₂ + π / 2 + β₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hg3 : g ≤ π / 2 - β₂ - α₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg4 : g ≤ π := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg : 0 < g := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) hπ))
  have hgap : ∀ w : ℂ, w.im ∈ Icc β₁ β₂ →
      g ≤ min α₂ (π / 2 - w.im) - max α₁ (-π / 2 - w.im) := fun w hw => by
    have hA : max α₁ (-π / 2 - w.im) ≤ α₂ - g := max_le (by linarith) (by linarith [hw.1])
    have hB : max α₁ (-π / 2 - w.im) ≤ π / 2 - w.im - g :=
      max_le (by linarith [hw.2]) (by linarith)
    rw [le_sub_iff_add_le]
    exact le_min (by linarith) (by linarith)
  -- one piece of height at most `g / 4`
  have hpiece : ∀ y₁ y₂ : ℝ, β₁ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ β₂ → y₂ ≤ y₁ + g / 4 →
      HasAsymptoticExpansion
        (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂})
        (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + lam) * w))
        (fun n => a n * Gamma (n + lam)) (transform f α₁ α₂) := by
    intro y₁ y₂ hy₁ hy hy₂ hyg
    obtain ⟨hθ₁, hθ₂, hθB⟩ := rayAngle_bounds (hgap ⟨0, y₁⟩ ⟨hy₁, hy.trans hy₂⟩)
    simp only at hθB
    refine hasAsymptoticExpansion_transform_piece (γ₁ := α₁ + g / 4) (γ₂ := α₂ - g / 4)
      (B := π / 2 - g / 4) (θ := rayAngle α₁ α₂ ⟨0, y₁⟩) hf hlam (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (fun y hy' => ?_) (fun w hw => ?_)
    · rw [abs_le] at hθB ⊢
      constructor <;> linarith [hy'.1, hy'.2]
    · obtain ⟨h1, h2, h3⟩ := rayAngle_bounds (hgap w ⟨hy₁.trans hw.1, hw.2.trans hy₂⟩)
      exact ⟨⟨by linarith, by linarith⟩, h3.trans (by linarith)⟩
  -- induction on the number of pieces
  have hind : ∀ n : ℕ, ∀ y₁ y₂ : ℝ, β₁ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ β₂ →
      y₂ ≤ y₁ + (n + 1) * (g / 4) →
      HasAsymptoticExpansion
        (comap (fun w : ℂ => w.re) atTop ⊓ 𝓟 {w : ℂ | y₁ ≤ w.im ∧ w.im ≤ y₂})
        (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + lam) * w))
        (fun n => a n * Gamma (n + lam)) (transform f α₁ α₂) := by
    intro n
    induction n with
    | zero =>
      intro y₁ y₂ hy₁ hy hy₂ hyg
      exact hpiece y₁ y₂ hy₁ hy hy₂ (by simpa using hyg)
    | succ n ih =>
      intro y₁ y₂ hy₁ hy hy₂ hyg
      rcases le_or_gt y₂ (y₁ + g / 4) with h | h
      · exact hpiece y₁ y₂ hy₁ hy hy₂ h
      · refine hasAsymptoticExpansion_strip_union (m := y₁ + g / 4)
          (hpiece y₁ _ hy₁ (by linarith) (by linarith) le_rfl)
          (ih _ _ (by linarith) h.le hy₂ ?_)
        push_cast at hyg
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((β₂ - β₁) / (g / 4))
  refine hind n β₁ β₂ le_rfl hβ le_rfl ?_
  rw [div_le_iff₀ (by positivity)] at hn
  nlinarith


end Asymptotics.LiftedWatson
