/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Basics.Basic
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
import DLMFMathlib.Analysis.Complex.Sector
import Mathlib.Analysis.Complex.LocallyUniformLimit
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Order symbols and asymptotic expansions (DLMF §2.1)

The definitions 2.1.1–2.1.3 of `∼`, `o` and `O` are Mathlib's `Asymptotics.IsEquivalent`,
`Asymptotics.IsLittleO` and `Asymptotics.IsBigO` (pointers in
`DLMF.AsymptoticApproximations.Basics.MathlibCoverage`). This file has the examples
2.1.4–2.1.9, the integration rules 2.1.11–2.1.12, Ritt's theorem, and the Poincaré and
generalized expansions of §2.1(iii)–(v).

## Main results

* `tanh_isEquivalent_id`, `exp_neg_isLittleO_one`, `cexp_neg_isLittleO_one_sector`,
  `sin_pi_mul_add_inv_isBigO`, `cexp_mul_I_isBigO_one`, `tsum_tail_isBigO_pow`,
  `cexp_sub_one_sub_isBigO_sq`: the examples 2.1.4–2.1.9.
* `integral_Ioi_isEquivalent_of_isEquivalent_cpow`, `intervalIntegral_isEquivalent_cpow`,
  `intervalIntegral_isEquivalent_log`, `exists_tendsto_intervalIntegral_of_isEquivalent_cpow`:
  integration of asymptotic relations (DLMF 2.1.11–2.1.12).
* `ritt_isBigO`, `ritt_isLittleO`: Ritt's theorem (§2.1(ii)).
* `hasPoincareExpansion_iff_tendsto`: the characterization 2.1.15.
* `hasPoincareExpansion_of_hasSum`: convergent series are asymptotic expansions.
* `HasPoincareExpansion.add`, `HasPoincareExpansion.mul`, `HasPoincareExpansion.inv`,
  `HasPoincareExpansion.pow`, `HasPoincareExpansion.unique`: the algebra and uniqueness of
  Poincaré expansions (§2.1(iii)), through the project's
  `Asymptotics.HasAsymptoticPowerSeries`.
* `hasPoincareExpansion_zero`, `hasPoincareExpansion_cexp_neg`: null expansions (DLMF 2.1.17).
* `exists_hasPoincareExpansion_sector`, `exists_hasPoincareExpansion_sector'`: the Borel–Ritt
  theorem in a sector (§2.1(iii)).
* `hasUniformPoincareExpansion_iff`: the explicit form of uniformity (DLMF 2.1.18, §2.1(iv)).
* `hasGeneralizedAsymptoticExpansion_convergent_ne`: generalized expansions (§2.1(v)).
-/

public noncomputable section

open Filter Finset Asymptotics Bornology Complex
open scoped Topology Real

namespace DLMF.AsymptoticApproximations

/-! ### §2.1(i): examples -/

/-- DLMF 2.1.4: `tanh x ∼ x` as `x → 0` in `ℂ`. Stated along the full neighbourhood filter
`𝓝 0` (at `x = 0` both sides vanish), which is stronger than along `𝓝[≠] 0`. -/
@[dlmf 2.1.E4]
theorem tanh_isEquivalent_id : (fun x : ℂ => Complex.tanh x) ~[𝓝 0] fun x => x := by
  have hd : HasDerivAt Complex.tanh 1 0 := by
    have h := (Complex.hasDerivAt_sinh 0).div (Complex.hasDerivAt_cosh 0) (by simp)
    simp only [Complex.cosh_zero, Complex.sinh_zero, mul_zero, sub_zero, one_pow, div_one,
      mul_one] at h
    have he : Complex.sinh / Complex.cosh = Complex.tanh :=
      funext fun x => (Complex.tanh_eq_sinh_div_cosh x).symm
    rwa [he] at h
  have h := hd.isLittleO
  simp only [Complex.tanh_zero, sub_zero, smul_eq_mul, mul_one] at h
  exact h

/-- DLMF 2.1.5: `e^{-x} = o(1)` as `x → +∞` in `ℝ`. -/
@[dlmf 2.1.E5]
theorem exp_neg_isLittleO_one :
    (fun x : ℝ => Real.exp (-x)) =o[atTop] fun _ => (1 : ℝ) :=
  (isLittleO_one_iff ℝ).mpr Real.tendsto_exp_neg_atTop_nhds_zero

/-- DLMF §2.1(i), after 2.1.7: 2.1.5 holds as `x → ∞` in the whole closed sector
`|ph x| ≤ ½π - δ`, written here as `δ' |x| ≤ ℜx` with `δ' = sin δ > 0` (the filter
`Asymptotics.sectorAtTop δ'`); this covers every fixed ray in `|ph x| < ½π`. -/
@[dlmf 2.1.i]
theorem cexp_neg_isLittleO_one_sector {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ => Complex.exp (-z)) =o[sectorAtTop δ] fun _ => (1 : ℂ) := by
  refine (isLittleO_one_iff ℂ).mpr ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ => Real.exp (-(δ * ‖z‖))) (sectorAtTop δ) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_norm_sectorAtTop δ).const_mul_atTop hδ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [show ∀ᶠ z in sectorAtTop δ, δ * ‖z‖ ≤ z.re from
    eventually_inf_principal.mpr (Eventually.of_forall fun z hz => hz)] with z hz
  rw [Complex.norm_exp, neg_re]
  exact Real.exp_le_exp.mpr (by linarith)

/-- DLMF §2.1(i), after 2.1.7: 2.1.5 does not hold as `x → ∞` in the open half-plane
`|ph x| < ½π`: along `x = 1 + it`, `|e^{-x}| = e^{-1}`. -/
@[dlmf 2.1.i]
theorem not_cexp_neg_isLittleO_one_halfPlane :
    ¬ (fun z : ℂ => Complex.exp (-z)) =o[comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z | 0 < z.re}]
      fun _ => (1 : ℂ) := by
  intro h
  have ht := ((isLittleO_one_iff ℂ).mp h).norm
  set γ : ℝ → ℂ := fun t => 1 + t * I with hγ
  have hγt : Tendsto γ atTop (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z | 0 < z.re}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr
      (Eventually.of_forall fun t => by simp [hγ])⟩
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    calc t ≤ |t| := le_abs_self t
      _ = |(γ t).im| := by simp [hγ]
      _ ≤ ‖γ t‖ := Complex.abs_im_le_norm _
  have h2 := ht.comp hγt
  have h3 : (fun t => ‖Complex.exp (-γ t)‖) = fun _ => Real.exp (-1) := by
    funext t; simp [hγ, Complex.norm_exp]
  simp only [Function.comp_def, h3, norm_zero] at h2
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique tendsto_const_nhds h2)

/-- DLMF 2.1.6: `sin(πx + x⁻¹) = O(x⁻¹)` as `x → ±∞` in `ℤ` (the bound holds for every
integer, with constant `1`). -/
@[dlmf 2.1.E6]
theorem sin_pi_mul_add_inv_isBigO :
    (fun n : ℤ => Real.sin (π * n + (n : ℝ)⁻¹)) =O[atTop ⊔ atBot] fun n => (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have h1 : |((-1 : ℝ) ^ n)| = 1 := by simp
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show π * n + (n : ℝ)⁻¹ = (n : ℝ)⁻¹ + n * π by ring, Real.sin_add_int_mul_pi, abs_mul, h1,
    one_mul]
  exact Real.abs_sin_le_abs

/-- DLMF 2.1.7: `e^{ix} = O(1)` for `x ∈ ℝ`, on the whole real line (the filter `⊤`; see the
remark after 2.1.3). -/
@[dlmf 2.1.E7]
theorem cexp_mul_I_isBigO_one :
    (fun x : ℝ => Complex.exp (x * I)) =O[⊤] fun _ => (1 : ℝ) :=
  isBigO_top.mpr ⟨1, fun x => by simp [Complex.norm_exp_ofReal_mul_I]⟩

/-- DLMF 2.1.8: if `∑ aₛ zˢ` converges for all sufficiently small `|z|`, then for each
`n ≥ 0`, `∑_{s ≥ n} aₛ zˢ = O(zⁿ)` as `z → 0` in `ℂ`. -/
@[dlmf 2.1.E8]
theorem tsum_tail_isBigO_pow {a : ℕ → ℂ}
    (ha : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → Summable fun s => a s * z ^ s) (n : ℕ) :
    (fun z : ℂ => ∑' s, a (s + n) * z ^ (s + n)) =O[𝓝 0] fun z => z ^ n := by
  obtain ⟨r, hr, hs⟩ := ha
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsρ : Summable fun s => a s * (ρ : ℂ) ^ s :=
    hs ρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; linarith)
  clear_value ρ
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, ‖a s‖ * ρ ^ s ≤ C := by
    have ht := hsρ.tendsto_atTop_zero.norm
    rw [← Nat.cofinite_eq_atTop] at ht
    obtain ⟨C, hC⟩ := ht.bddAbove_range_of_cofinite
    refine ⟨C, fun s => ?_⟩
    have := hC ⟨s, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0] using this
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ ‖a 0‖ * ρ ^ 0).trans (hC 0)
  refine IsBigO.of_bound (2 * C / ρ ^ n) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ0)] with z hz
  rw [mem_ball_zero_iff] at hz
  have hq : ‖z‖ / ρ < 1 / 2 := by rw [div_lt_iff₀ hρ0]; linarith
  have hq0 : 0 ≤ ‖z‖ / ρ := by positivity
  have hgeom : HasSum (fun s : ℕ => C / ρ ^ n * ‖z‖ ^ n * (‖z‖ / ρ) ^ s)
      (C / ρ ^ n * ‖z‖ ^ n * (1 - ‖z‖ / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hb : ∀ s, ‖a (s + n) * z ^ (s + n)‖ ≤ C / ρ ^ n * ‖z‖ ^ n * (‖z‖ / ρ) ^ s := by
    intro s
    have h1 : ‖a (s + n)‖ ≤ C / ρ ^ (s + n) := by
      rw [le_div_iff₀ (by positivity)]; exact hC _
    rw [norm_mul, norm_pow]
    calc ‖a (s + n)‖ * ‖z‖ ^ (s + n) ≤ C / ρ ^ (s + n) * ‖z‖ ^ (s + n) := by gcongr
      _ = C / ρ ^ n * ‖z‖ ^ n * (‖z‖ / ρ) ^ s := by
        rw [div_pow, pow_add, pow_add]; ring
  refine (tsum_of_norm_bounded hgeom hb).trans ?_
  rw [norm_pow]
  have h2 : (1 - ‖z‖ / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc C / ρ ^ n * ‖z‖ ^ n * (1 - ‖z‖ / ρ)⁻¹ ≤ C / ρ ^ n * ‖z‖ ^ n * 2 := by gcongr
    _ = 2 * C / ρ ^ n * ‖z‖ ^ n := by ring

/-- DLMF 2.1.9: `e^z = 1 + z + O(z²)` as `z → 0` in `ℂ`. -/
@[dlmf 2.1.E9]
theorem cexp_sub_one_sub_isBigO_sq :
    (fun z : ℂ => Complex.exp z - 1 - z) =O[𝓝 0] fun z => z ^ 2 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [mem_closedBall_zero_iff] at hz
  simpa [norm_pow] using Complex.norm_exp_sub_one_sub_id_le hz

/-! ### §2.1(ii): integration and differentiation -/

/-- DLMF 2.1.11: if `f` is continuous on `[x₀, ∞)` and `f(x) ∼ x^ν` as `x → +∞`, with
`ℜν < -1`, then `∫ₓ^∞ f(t) dt ∼ -x^{ν+1}/(ν+1)`. The integrals converge absolutely (a
consequence of the hypotheses). -/
@[dlmf 2.1.E11]
theorem integral_Ioi_isEquivalent_of_isEquivalent_cpow {f : ℝ → ℂ} {ν : ℂ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hf : ContinuousOn f (Set.Ici x₀)) (hν : ν.re < -1)
    (hfν : f ~[atTop] fun x => (x : ℂ) ^ ν) :
    (fun x => ∫ t in Set.Ioi x, f t) ~[atTop] fun x => -(x : ℂ) ^ (ν + 1) / (ν + 1) := by
  exact hfν.integral_Ioi_cpow hx₀ hf hν

/-- DLMF 2.1.12, case `ℜν < -1`: under the hypotheses of 2.1.11 the integral `∫_{x₀}^x f`
tends to a constant (DLMF: `∫ f(x) dx ∼` a constant). -/
@[dlmf 2.1.E12]
theorem exists_tendsto_intervalIntegral_of_isEquivalent_cpow {f : ℝ → ℂ} {ν : ℂ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hf : ContinuousOn f (Set.Ici x₀)) (hν : ν.re < -1)
    (hfν : f ~[atTop] fun x => (x : ℂ) ^ ν) :
    ∃ C : ℂ, Tendsto (fun x => ∫ t in x₀..x, f t) atTop (𝓝 C) := by
  have hi := hf.integrableOn_Ici_of_isBigO_cpow hx₀ hν hfν.isBigO
  exact ⟨_, MeasureTheory.intervalIntegral_tendsto_integral_Ioi x₀
    (hi.mono_set Set.Ioi_subset_Ici_self) tendsto_id⟩

/-- DLMF 2.1.12, case `ν = -1`: if `f` is continuous and `f(x) ∼ x⁻¹`, then
`∫_{x₀}^x f(t) dt ∼ ln x`. -/
@[dlmf 2.1.E12]
theorem intervalIntegral_isEquivalent_log {f : ℝ → ℂ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hf : ContinuousOn f (Set.Ici x₀)) (hfν : f ~[atTop] fun x => (x : ℂ)⁻¹) :
    (fun x => ∫ t in x₀..x, f t) ~[atTop] fun x => (Real.log x : ℂ) := by
  exact hfν.intervalIntegral_inv hx₀ hf

/-- DLMF 2.1.12, case `ℜν > -1`: if `f` is continuous and `f(x) ∼ x^ν`, then
`∫_{x₀}^x f(t) dt ∼ x^{ν+1}/(ν+1)`. -/
@[dlmf 2.1.E12]
theorem intervalIntegral_isEquivalent_cpow {f : ℝ → ℂ} {ν : ℂ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hf : ContinuousOn f (Set.Ici x₀)) (hν : -1 < ν.re)
    (hfν : f ~[atTop] fun x => (x : ℂ) ^ ν) :
    (fun x => ∫ t in x₀..x, f t) ~[atTop] fun x => (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  exact hfν.intervalIntegral_cpow hx₀ hf hν

/-- Eventual assertions in a sector can be stated using one radial cutoff. -/
private lemma eventually_norm_sector_iff (S : Set ℂ) (P : ℂ → Prop) :
    (∀ᶠ z in comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 S, P z) ↔
      ∃ A : ℝ, ∀ z, A ≤ ‖z‖ → z ∈ S → P z := by
  rw [((atTop_basis.comap (fun z : ℂ => ‖z‖)).inf_principal S).eventually_iff]
  simp only [true_and, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, fun z hz hs => hA ⟨hz, hs⟩⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, fun z hz => hA z hz.1 hz.2⟩

/-- The Cauchy estimate has a constant independent of the size of the eventual power
bound, so the same estimate handles both big-O and little-o. -/
private lemma ritt_derivative_bound {f : ℂ → ℂ} {θ ω ω' R ν : ℝ}
    (hω : ω ≤ π) (hωω' : ω' < ω)
    (hf : DifferentiableOn ℂ f (rittSector θ ω R)) :
    ∃ K > 0, ∀ B : ℝ, 0 ≤ B →
      (∀ᶠ z in comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittSector θ ω R),
        ‖f z‖ ≤ B * ‖z‖ ^ ν) →
      ∀ᶠ z in comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittClosedSector θ ω'),
        ‖deriv f z‖ ≤ K * B * ‖z‖ ^ (ν - 1) := by
  obtain ⟨K, hK, hder⟩ := Complex.exists_pos_norm_deriv_le_of_sector_bound hω hωω' θ ν
  refine ⟨K, hK, fun B hB hbound => ?_⟩
  obtain ⟨A, hA⟩ := (eventually_norm_sector_iff _ _).mp hbound
  refine (eventually_norm_sector_iff _ _).mpr ⟨2 * max (max A R) 0 + 1, fun z hz harg => ?_⟩
  have hfn : DifferentiableOn ℂ f
      {w | max A R < ‖w‖ ∧ |(w * exp (-(θ * I))).arg| < ω} := hf.mono fun w hw =>
    ⟨(le_max_right A R).trans_lt hw.1, hw.2⟩
  refine hder f (max A R) B hB hfn (fun w hw hwa => ?_) z (by linarith) harg
  exact hA w ((le_max_left A R).trans_lt hw).le ⟨(le_max_right A R).trans_lt hw, hwa⟩

/-- DLMF §2.1(ii), **Ritt's theorem**: if `f` is analytic in the sector
`𝐒 = {R < |z|, |ph(z e^{-iθ})| < ω}` and `f(z) = O(z^ν)` as `z → ∞` in `𝐒` (`ν` real, so
`|z^ν| = |z|^ν`), then `f'(z) = O(z^{ν-1})` as `z → ∞` in every closed sector
`|ph(z e^{-iθ})| ≤ ω'`, `ω' < ω`, properly interior to `𝐒` with the same vertex. -/
@[dlmf 2.1.ii]
theorem ritt_isBigO {f : ℂ → ℂ} {θ ω ω' R ν : ℝ} (hω : ω ≤ π) (hωω' : ω' < ω)
    (hf : DifferentiableOn ℂ f (rittSector θ ω R))
    (hfν : f =O[comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittSector θ ω R)] fun z => ‖z‖ ^ ν) :
    deriv f =O[comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittClosedSector θ ω')]
      fun z => ‖z‖ ^ (ν - 1) := by
  obtain ⟨K, hK, hb⟩ := ritt_derivative_bound (ν := ν) hω hωω' hf
  obtain ⟨C, hC, hbound⟩ := hfν.exists_pos
  refine IsBigO.of_bound (K * C) ?_
  have h := hb C hC.le (by
    filter_upwards [hbound.bound] with z hz
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) ν)] using hz)
  filter_upwards [h] with z hz
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (ν - 1))] using hz

/-- DLMF §2.1(ii): Ritt's theorem with both `O`'s replaced by `o`'s. -/
@[dlmf 2.1.ii]
theorem ritt_isLittleO {f : ℂ → ℂ} {θ ω ω' R ν : ℝ} (hω : ω ≤ π)
    (hωω' : ω' < ω) (hf : DifferentiableOn ℂ f (rittSector θ ω R))
    (hfν : f =o[comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittSector θ ω R)] fun z => ‖z‖ ^ ν) :
    deriv f =o[comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 (rittClosedSector θ ω')]
      fun z => ‖z‖ ^ (ν - 1) := by
  obtain ⟨K, hK, hb⟩ := ritt_derivative_bound (ν := ν) hω hωω' hf
  refine IsLittleO.of_bound fun ε hε => ?_
  have he : 0 < ε / K := div_pos hε hK
  have h := hb (ε / K) he.le (by
    filter_upwards [hfν.bound he] with z hz
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) ν)] using hz)
  filter_upwards [h] with z hz
  rw [show K * (ε / K) = ε by field_simp] at hz
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (ν - 1))] using hz

/-! ### §2.1(iii): Poincaré asymptotic expansions -/

section Poincare

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Nonvanishing under the stated hypotheses: `∀ᶠ x in cobounded 𝕜 ⊓ 𝓟 X, x ≠ 0`. -/
private lemma eventually_ne_zero_cobounded_inf_principal (X : Set 𝕜) :
    ∀ᶠ x in cobounded 𝕜 ⊓ 𝓟 X, x ≠ 0 :=
  (eventually_ne_cobounded (0 : 𝕜)).filter_mono inf_le_left

/-- A formal power series is the series of its coefficients. -/
private lemma powerSeries_mk_coeff (P : PowerSeries 𝕜) :
    PowerSeries.mk (fun n => PowerSeries.coeff n P) = P :=
  PowerSeries.ext fun n => by simp

/-- The map `(fun x : 𝕜 => x⁻¹)` tends to `(𝓝 0)` along `(cobounded 𝕜 ⊓ 𝓟 X)`. -/
private lemma tendsto_inv_cobounded_inf_principal (X : Set 𝕜) :
    Tendsto (fun x : 𝕜 => x⁻¹) (cobounded 𝕜 ⊓ 𝓟 X) (𝓝 0) :=
  tendsto_inv₀_cobounded.mono_left inf_le_left

/-- DLMF 2.1.15: the Poincaré expansion 2.1.13 is equivalent to
`xⁿ (f(x) - ∑_{s<n} aₛ x⁻ˢ) → aₙ` as `x → ∞` in `𝐗`, for each `n = 0, 1, 2, …`. -/
@[dlmf 2.1.E15]
theorem hasPoincareExpansion_iff_tendsto {X : Set 𝕜} {a : ℕ → E} {f : 𝕜 → E} :
    HasPoincareExpansion X a f ↔
      ∀ n : ℕ, Tendsto (fun x => x ^ n • poincareRemainder a f n x) (cobounded 𝕜 ⊓ 𝓟 X)
        (𝓝 (a n)) := by
  set l := cobounded 𝕜 ⊓ 𝓟 X
  have hne := eventually_ne_zero_cobounded_inf_principal X
  have hrec : ∀ n x, poincareRemainder a f n x =
      x⁻¹ ^ n • a n + poincareRemainder a f (n + 1) x := fun n x => by
    simp only [poincareRemainder, sum_range_succ]; abel
  constructor
  · intro h n
    have h1 : (fun x => x ^ n • poincareRemainder a f (n + 1) x) =O[l] fun x => x⁻¹ := by
      have := (isBigO_refl (fun x : 𝕜 => x ^ n) l).smul (h (n + 1))
      refine this.congr' EventuallyEq.rfl ?_
      filter_upwards [hne] with x hx
      rw [smul_eq_mul, inv_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx),
        one_mul]
    have h2 : Tendsto (fun x => x ^ n • poincareRemainder a f (n + 1) x) l (𝓝 0) :=
      h1.trans_tendsto (tendsto_inv_cobounded_inf_principal X)
    have h3 := h2.const_add (a n)
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hne] with x hx
    rw [hrec n x, smul_add, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hx), one_smul]
  · intro h n
    have h1 := (isBigO_refl (fun x : 𝕜 => x⁻¹ ^ n) l).smul ((h n).isBigO_one 𝕜)
    refine (h1.congr' ?_ ?_)
    · filter_upwards [hne] with x hx
      rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hx), one_smul]; rfl
    · exact Eventually.of_forall fun x => by simp

/-- DLMF §2.1(iii), after 2.1.15: if `∑ aₛ x⁻ˢ` converges for all sufficiently large `|x|`,
then it is the asymptotic expansion of its sum as `x → ∞` in `ℂ`. -/
@[dlmf 2.1.iii]
theorem hasPoincareExpansion_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ x : ℂ, R < ‖x‖ → HasSum (fun s => a s * x⁻¹ ^ s) (f x)) :
    HasPoincareExpansion Set.univ a f := by
  intro n
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hsum : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → Summable fun s => a s * z ^ s := by
    refine ⟨R'⁻¹, inv_pos.mpr hR', fun z hz => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact summable_of_ne_finset_zero (s := {0}) fun s hs => by
        simp only [Finset.mem_singleton] at hs; simp [zero_pow hs]
    · have hlt : R < ‖z⁻¹‖ := by
        rw [norm_inv]
        have : R' < ‖z‖⁻¹ := by
          rw [lt_inv_comm₀ hR' (norm_pos_iff.mpr hz0)]; exact hz
        linarith [le_max_left R 0]
      simpa using (hf z⁻¹ hlt).summable
  have h8 := (tsum_tail_isBigO_pow hsum n).comp_tendsto
      (tendsto_inv_cobounded_inf_principal (𝕜 := ℂ) Set.univ)
  refine (h8.congr' ?_ (Eventually.of_forall fun x => rfl))
  have hev : ∀ᶠ x in cobounded ℂ ⊓ 𝓟 Set.univ, R < ‖x‖ :=
    ((tendsto_norm_cobounded_atTop).eventually (eventually_gt_atTop R)).filter_mono inf_le_left
  filter_upwards [hev] with x hx
  have hs := (hf x hx)
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add n]
  simp [mul_comm]

/-- Poincaré expansions are asymptotic power series in the variable `x⁻¹`, so the algebra of
`Asymptotics.HasAsymptoticPowerSeries` applies (DLMF §2.1(iii)). -/
theorem hasPoincareExpansion_iff_hasAsymptoticPowerSeries {X : Set 𝕜} {a : ℕ → 𝕜}
    {f : 𝕜 → 𝕜} :
    HasPoincareExpansion X a f ↔
      HasAsymptoticPowerSeries (cobounded 𝕜 ⊓ 𝓟 X) (fun x => x⁻¹) (PowerSeries.mk a) f := by
  simp [HasPoincareExpansion, HasAsymptoticPowerSeries]

/-- DLMF §2.1(iii): Poincaré expansions can be added. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.add {X : Set 𝕜} {a b : ℕ → E} {f g : 𝕜 → E}
    (hf : HasPoincareExpansion X a f) (hg : HasPoincareExpansion X b g) :
    HasPoincareExpansion X (a + b) (f + g) :=
  HasAsymptoticExpansion.add hf hg

/-- DLMF §2.1(iii): Poincaré expansions can be subtracted. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.sub {X : Set 𝕜} {a b : ℕ → E} {f g : 𝕜 → E}
    (hf : HasPoincareExpansion X a f) (hg : HasPoincareExpansion X b g) :
    HasPoincareExpansion X (a - b) (f - g) :=
  HasAsymptoticExpansion.sub hf hg

/-- DLMF §2.1(iii): Poincaré expansions can be multiplied, the coefficients of the product
being those of the Cauchy product of the formal series. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.mul {X : Set 𝕜} {a b : ℕ → 𝕜} {f g : 𝕜 → 𝕜}
    (hf : HasPoincareExpansion X a f) (hg : HasPoincareExpansion X b g) :
    HasPoincareExpansion X (fun n => PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b))
      (fun x => f x * g x) := by
  rw [hasPoincareExpansion_iff_hasAsymptoticPowerSeries] at hf hg ⊢
  rw [powerSeries_mk_coeff]; exact hf.mul (tendsto_inv_cobounded_inf_principal X) hg

/-- DLMF §2.1(iii): division (reciprocal) of a Poincaré expansion with `a₀ ≠ 0`; the
coefficients are those of the reciprocal formal series. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.inv {X : Set 𝕜} {a : ℕ → 𝕜} {f : 𝕜 → 𝕜}
    (hf : HasPoincareExpansion X a f) (ha : a 0 ≠ 0) :
    HasPoincareExpansion X (fun n => PowerSeries.coeff n (PowerSeries.mk a)⁻¹)
      (fun x => (f x)⁻¹) := by
  rw [hasPoincareExpansion_iff_hasAsymptoticPowerSeries] at hf ⊢
  rw [powerSeries_mk_coeff];
      exact hf.inv (tendsto_inv_cobounded_inf_principal X) (by simpa using ha)

/-- DLMF §2.1(iii): natural powers of a Poincaré expansion. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.pow {X : Set 𝕜} {a : ℕ → 𝕜} {f : 𝕜 → 𝕜}
    (hf : HasPoincareExpansion X a f) (m : ℕ) :
    HasPoincareExpansion X (fun n => PowerSeries.coeff n (PowerSeries.mk a ^ m))
      (fun x => f x ^ m) := by
  rw [hasPoincareExpansion_iff_hasAsymptoticPowerSeries] at hf ⊢
  rw [powerSeries_mk_coeff]; exact hf.pow (tendsto_inv_cobounded_inf_principal X) m

/-- DLMF §2.1(iii): uniqueness of Poincaré expansions (2.1.14) as `x → ∞` in an unbounded
set `𝐗`. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansion.unique {X : Set 𝕜} {a b : ℕ → E} {f : 𝕜 → E}
    (hX : (cobounded 𝕜 ⊓ 𝓟 X).NeBot) (ha : HasPoincareExpansion X a f)
    (hb : HasPoincareExpansion X b f) : a = b := by
  refine HasAsymptoticExpansion.unique ?_ (fun n => ?_) ha hb
  · intro n
    have h := (isLittleO_one_iff 𝕜).mpr (tendsto_inv_cobounded_inf_principal (𝕜 := 𝕜) X)
    have := h.mul_isBigO (isBigO_refl (fun x : 𝕜 => x⁻¹ ^ n) (cobounded 𝕜 ⊓ 𝓟 X))
    simpa [pow_succ, mul_comm] using this
  · exact ((eventually_ne_zero_cobounded_inf_principal X).mono fun x hx =>
        pow_ne_zero n (inv_ne_zero hx)).frequently

/-- DLMF 2.1.16 (uniqueness, §2.1(iii)): expansions at a finite point `c` are unique when `c`
is a limit point of `𝐗`. -/
@[dlmf 2.1.iii]
theorem HasPoincareExpansionAt.unique {X : Set 𝕜} {c : 𝕜} {a b : ℕ → E} {f : 𝕜 → E}
    (hX : (𝓝[X \ {c}] c).NeBot) (ha : HasPoincareExpansionAt X c a f)
    (hb : HasPoincareExpansionAt X c b f) : a = b := by
  have hle : 𝓝[X \ {c}] c ≤ 𝓝[X] c := nhdsWithin_mono _ Set.sdiff_subset
  have ha' := fun N => (ha N).mono hle
  have hb' := fun N => (hb N).mono hle
  refine HasAsymptoticExpansion.unique (l := 𝓝[X \ {c}] c) ?_ (fun n => ?_) ha' hb'
  · intro n
    have h0 : Tendsto (fun x : 𝕜 => x - c) (𝓝[X \ {c}] c) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h := ((isLittleO_one_iff 𝕜).mpr h0).mul_isBigO
      (isBigO_refl (fun x : 𝕜 => (x - c) ^ n) (𝓝[X \ {c}] c))
    simpa [pow_succ, mul_comm] using h
  · refine (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_ne_zero n (sub_ne_zero.mpr hx.2)

end Poincare

/-- DLMF 2.1.17: in the sector `|ph z| ≤ ½π - δ` (here `δ' |z| ≤ ℜz`, `δ' > 0`) the function
`0` has the null asymptotic expansion `0 + 0·z⁻¹ + 0·z⁻² + ⋯`. -/
@[dlmf 2.1.E17]
theorem hasPoincareExpansion_zero {δ : ℝ} :
    HasPoincareExpansion (𝕜 := ℂ) {z : ℂ | δ * ‖z‖ ≤ z.re} (fun _ => (0 : ℂ)) fun _ => 0 :=
  fun n => by simpa using isBigO_zero _ _

/-- DLMF 2.1.17: `e^{-z}` has the null asymptotic expansion as `z → ∞` in the sector
`δ |z| ≤ ℜz` (`|ph z| ≤ arccos δ < ½π`). -/
@[dlmf 2.1.E17, dlmf 2.1.iii]
theorem hasPoincareExpansion_cexp_neg {δ : ℝ} (hδ : 0 < δ) :
    HasPoincareExpansion (𝕜 := ℂ) {z : ℂ | δ * ‖z‖ ≤ z.re} (fun _ => (0 : ℂ))
      fun z => Complex.exp (-z) := by
  intro n
  simp only [smul_zero, sum_const_zero, sub_zero]
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) l atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun z : ℂ => (δ * ‖z‖) ^ n * Real.exp (-(δ * ‖z‖))) l (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (hnorm.const_mul_atTop hδ)
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ z in l, (δ * ‖z‖) ^ n * Real.exp (-(δ * ‖z‖)) ≤ C :=
    ⟨1, hlim.eventually (ge_mem_nhds one_pos)⟩
  refine IsBigO.of_bound (C / δ ^ n) ?_
  have hsec : ∀ᶠ z in l, δ * ‖z‖ ≤ z.re := eventually_inf_principal.mpr
    (Eventually.of_forall fun z hz => hz)
  have hne : ∀ᶠ z in l, z ≠ 0 := (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  filter_upwards [hC, hsec, hne] with z hz hzs hz0
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Complex.norm_exp, neg_re, norm_pow, norm_inv]
  have h1 : Real.exp (-z.re) ≤ Real.exp (-(δ * ‖z‖)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(δ * ‖z‖)) ≤ C / δ ^ n * ‖z‖⁻¹ ^ n := by
    rw [mul_pow] at hz
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow]
    calc Real.exp (-(δ * ‖z‖)) * δ ^ n
        = δ ^ n * ‖z‖ ^ n * Real.exp (-(δ * ‖z‖)) * (‖z‖ ^ n)⁻¹ := by
          field_simp
      _ ≤ C * (‖z‖ ^ n)⁻¹ := by gcongr
  linarith

/-- DLMF 2.1.17: `e^{-√z}` (principal value) has the null asymptotic expansion as `z → ∞` in
the sector `δ |z| ≤ ℜz`. -/
@[dlmf 2.1.E17, dlmf 2.1.iii]
theorem hasPoincareExpansion_cexp_neg_sqrt {δ : ℝ} (hδ : 0 < δ) :
    HasPoincareExpansion (𝕜 := ℂ) {z : ℂ | δ * ‖z‖ ≤ z.re} (fun _ => (0 : ℂ))
      fun z => Complex.exp (-z ^ (1 / 2 : ℂ)) := by
  intro n
  simp only [smul_zero, sum_const_zero, sub_zero]
  let l := cobounded ℂ ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  let g : ℂ → ℂ := fun z => z ^ (2⁻¹ : ℂ)
  have hg_norm (z : ℂ) : ‖g z‖ = Real.sqrt ‖z‖ := by
    change ‖z ^ (2⁻¹ : ℂ)‖ = Real.sqrt ‖z‖
    rw [show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, Real.sqrt_eq_rpow]
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) l atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hg : Tendsto g l
      (cobounded ℂ ⊓ 𝓟 {w : ℂ | (1 / 2 : ℝ) * ‖w‖ ≤ w.re}) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · exact tendsto_norm_atTop_iff_cobounded.mp ((Real.tendsto_sqrt_atTop.comp hnorm).congr
        (fun z => (hg_norm z).symm))
    · filter_upwards [show ∀ᶠ z in l, δ * ‖z‖ ≤ z.re from
        eventually_inf_principal.mpr (Eventually.of_forall fun z hz => hz)] with z hz
      have hre : 0 ≤ z.re := (mul_nonneg hδ.le (norm_nonneg z)).trans hz
      change (1 / 2 : ℝ) * ‖g z‖ ≤ (g z).re
      rw [hg_norm, show (g z).re = Real.sqrt ((‖z‖ + z.re) / 2) from
        Complex.cpow_inv_two_re z]
      have hs := Real.sqrt_le_sqrt (show ‖z‖ / 4 ≤ (‖z‖ + z.re) / 2 by nlinarith [norm_nonneg z])
      rw [Real.sqrt_div (norm_nonneg z),
        show Real.sqrt (4 : ℝ) = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]] at hs
      linarith
  have h := (hasPoincareExpansion_cexp_neg (δ := 1 / 2) (by norm_num)) (2 * n)
  simp only [smul_zero, sum_const_zero, sub_zero] at h
  have hc := h.comp_tendsto hg
  have hb : (fun z => (g z)⁻¹ ^ (2 * n)) =O[l] fun z => z⁻¹ ^ n := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    have hs : ‖g z‖ ^ 2 = ‖z‖ := by rw [hg_norm, Real.sq_sqrt (norm_nonneg z)]
    simp only [one_mul, norm_pow, norm_inv]
    rw [inv_pow, pow_mul, hs, ← inv_pow]
  simpa only [Function.comp_def, g, one_div, l] using hc.trans hb

/-- `‖1 - e^{-ζ}‖ ≤ 2‖ζ‖` for `ℜζ ≥ 0`. -/
private lemma norm_one_sub_exp_neg_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖1 - exp (-ζ)‖ ≤ 2 * ‖ζ‖ ∧ ‖1 - exp (-ζ)‖ ≤ 2 := by
  have h2 : ‖1 - exp (-ζ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp, neg_re]
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hζ)
    linarith
  refine ⟨?_, h2⟩
  by_cases h : ‖ζ‖ ≤ 1
  · rw [norm_sub_rev]
    simpa using norm_exp_sub_one_le (x := -ζ) (by simpa using h)
  · linarith

/-- The real part of the principal `z^{1/4}` is at least `‖z‖^{1/4}/2`. -/
private lemma re_cpow_quarter_ge {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ (1 / 4 : ℝ) / 2 ≤ (z ^ (1 / 4 : ℂ)).re := by
  rw [cpow_def_of_ne_zero hz, exp_re]
  have hre : (log z * (1 / 4)).re = Real.log ‖z‖ / 4 := by
    simp [log_re]; ring
  have him : (log z * (1 / 4)).im = arg z / 4 := by
    simp [log_im]; ring
  rw [hre, him, show Real.log ‖z‖ / 4 = Real.log ‖z‖ * (1 / 4 : ℝ) by ring,
    ← Real.rpow_def_of_pos (norm_pos_iff.2 hz)]
  have hc : 1 / 2 ≤ Real.cos (arg z / 4) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := arg z / 4)
    have ha : |arg z| ≤ π := abs_arg_le_pi z
    have hsq : (arg z / 4) ^ 2 ≤ (π / 4) ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      gcongr
    have hpi := Real.pi_le_four
    have hpi0 := Real.pi_pos
    have : (π / 4) ^ 2 ≤ 1 := by rw [div_pow]; rw [div_le_one (by norm_num)]; nlinarith
    linarith
  have hp : 0 ≤ ‖z‖ ^ (1 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  nlinarith

/-- `e^{-c t^{1/4}} ≤ (4N)!/c^{4N} · t^{-N}` for `t > 0`. -/
private lemma exp_neg_rpow_quarter_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (N : ℕ) :
    Real.exp (-(c * t ^ (1 / 4 : ℝ))) ≤ (4 * N).factorial / c ^ (4 * N) * (t ^ N)⁻¹ := by
  have hr : 0 ≤ c * t ^ (1 / 4 : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hr (4 * N)
  have hpow : (c * t ^ (1 / 4 : ℝ)) ^ (4 * N) = c ^ (4 * N) * t ^ N := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)), ← Real.rpow_mul ht.le,
      show (1 / 4 : ℝ) * ((4 * N : ℕ) : ℝ) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hpow] at h
  rw [Real.exp_neg]
  have hpos : 0 < c ^ (4 * N) * t ^ N := by positivity
  have hf : (0 : ℝ) < (4 * N).factorial := by positivity
  rw [div_le_iff₀ hf] at h
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) = (4 * N).factorial / c ^ (4 * N) * (t ^ N)⁻¹ *
        (c ^ (4 * N) * t ^ N / (4 * N).factorial) := by
        field_simp
    _ ≤ (4 * N).factorial / c ^ (4 * N) * (t ^ N)⁻¹ * Real.exp (c * t ^ (1 / 4 : ℝ)) := by
        gcongr
        rw [div_le_iff₀ hf]; linarith

/-- The Borel–Ritt damping weights `bₛ = 1/((1 + ‖aₛ‖) 2^s)`. -/
private noncomputable def borelRittWeight (a : ℕ → ℂ) (s : ℕ) : ℝ := 1 / ((1 + ‖a s‖) * 2 ^ s)

/-- The terms `a_{k+1} z^{-(k+1)} (1 - exp(-b_{k+1} z^{1/4}))` of the Borel–Ritt sum. -/
private noncomputable def borelRittTerm (a : ℕ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  a (k + 1) * z⁻¹ ^ (k + 1) * (1 - exp (-((borelRittWeight a (k + 1) : ℂ) * z ^ (1 / 4 : ℂ))))

/-- The Borel–Ritt weight is positive on the stated sector. -/
private lemma borelRittWeight_pos (a : ℕ → ℂ) (s : ℕ) : 0 < borelRittWeight a s := by
  unfold borelRittWeight; positivity

/-- A product bound for the Borel–Ritt weight on the integration ray. -/
private lemma borelRittWeight_mul_le (a : ℕ → ℂ) (s : ℕ) :
    borelRittWeight a s * ‖a s‖ ≤ (1 / 2) ^ s := by
  unfold borelRittWeight
  rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [norm_nonneg (a s), pow_pos (two_pos (α := ℝ)) s]

/-- The rotated quarter-power weight has nonnegative real part. -/
private lemma re_weight_mul_cpow_quarter_nonneg (a : ℕ → ℂ) (s : ℕ) {z : ℂ} (hz : z ≠ 0) :
    0 ≤ ((borelRittWeight a s : ℂ) * z ^ (1 / 4 : ℂ)).re := by
  rw [re_ofReal_mul]
  exact mul_nonneg (borelRittWeight_pos a s).le
    ((by positivity : (0 : ℝ) ≤ ‖z‖ ^ (1 / 4 : ℝ) / 2).trans (re_cpow_quarter_ge hz))

/-- The exponential of the negative weight satisfies the decay majorant. -/
private lemma norm_exp_neg_weight_le (a : ℕ → ℂ) (s : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖exp (-((borelRittWeight a s : ℂ) * z ^ (1 / 4 : ℂ)))‖ ≤
      Real.exp (-(borelRittWeight a s / 2 * ‖z‖ ^ (1 / 4 : ℝ))) := by
  rw [Complex.norm_exp, neg_re, re_ofReal_mul]
  refine Real.exp_le_exp.2 ?_
  have := re_cpow_quarter_ge hz
  have hw := borelRittWeight_pos a s
  nlinarith

/-- The weighted Borel–Ritt summand satisfies its uniform norm estimate. -/
private lemma norm_borelRittTerm_le (a : ℕ → ℂ) (k : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖borelRittTerm a k z‖ ≤ (1 / 2) ^ k * (‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + 1))⁻¹) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := (norm_one_sub_exp_neg_le (re_weight_mul_cpow_quarter_nonneg a (k + 1) hz0)).1
  have hq : ‖z ^ (1 / 4 : ℂ)‖ = ‖z‖ ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, norm_cpow_real]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (borelRittWeight_pos a _).le, hq] at h1
  have hw := borelRittWeight_mul_le a (k + 1)
  rw [borelRittTerm, norm_mul, norm_mul, norm_pow, norm_inv, inv_pow]
  calc ‖a (k + 1)‖ * (‖z‖ ^ (k + 1))⁻¹ *
        ‖1 - exp (-((borelRittWeight a (k + 1) : ℂ) * z ^ (1 / 4 : ℂ)))‖
      ≤ ‖a (k + 1)‖ * (‖z‖ ^ (k + 1))⁻¹ *
        (2 * (borelRittWeight a (k + 1) * ‖z‖ ^ (1 / 4 : ℝ))) := by gcongr
    _ = 2 * (borelRittWeight a (k + 1) * ‖a (k + 1)‖) *
        (‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + 1))⁻¹) := by ring
    _ ≤ 2 * (1 / 2) ^ (k + 1) * (‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + 1))⁻¹) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- A refined norm estimate for the weighted Borel–Ritt summand. -/
private lemma norm_borelRittTerm_le' (a : ℕ → ℂ) (k : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖borelRittTerm a k z‖ ≤ (1 / 2) ^ k := by
  refine (norm_borelRittTerm_le a k hz).trans ?_
  have h1 : ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ ^ (k + 1) := by
    calc ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
      _ = ‖z‖ ^ 1 := Real.rpow_one _ |>.trans (pow_one _).symm
      _ ≤ ‖z‖ ^ (k + 1) := pow_le_pow_right₀ hz (by omega)
  have h2 : ‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + 1))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h1
  calc (1 / 2 : ℝ) ^ k * (‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + 1))⁻¹) ≤ (1 / 2) ^ k * 1 := by
        gcongr
    _ = _ := mul_one _

/-- DLMF §2.1(iii) (Borel–Ritt): for any coefficients `aₛ` and `θ ≤ π` there is a function
analytic in `{|z| > 1, |ph z| < θ}` with the Poincaré expansion `∑ aₛ z⁻ˢ` there. Stronger than
DLMF, which assumes `θ > 0`. The function is
`a₀ + ∑_{k ≥ 0} a_{k+1} z^{-(k+1)} (1 - exp(-b_{k+1} z^{1/4}))` with `bₛ = 1/((1 + ‖aₛ‖) 2^s)`. -/
@[dlmf 2.1.iii]
theorem exists_hasPoincareExpansion_sector' (a : ℕ → ℂ) {θ : ℝ} (hθπ : θ ≤ π) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 1 < ‖z‖ ∧ |arg z| < θ} ∧
      HasPoincareExpansion {z | 1 < ‖z‖ ∧ |arg z| < θ} a f := by
  set S : Set ℂ := {z | 1 < ‖z‖ ∧ |arg z| < θ} with hS
  have hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → Summable fun k => borelRittTerm a k z := fun z hz =>
    Summable.of_norm_bounded summable_geometric_two fun k => norm_borelRittTerm_le' a k hz
  refine ⟨fun z => a 0 + ∑' k, borelRittTerm a k z, ?_, ?_⟩
  · -- holomorphy
    set U : Set ℂ := {z | 1 < ‖z‖} ∩ slitPlane
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter isOpen_slitPlane
    have hSU : S ⊆ U := fun z hz => ⟨hz.1, mem_slitPlane_iff_arg.2
      ⟨fun h => by have := hz.2; rw [h, abs_of_pos Real.pi_pos] at this; linarith,
        norm_pos_iff.1 (by linarith [hz.1])⟩⟩
    refine (DifferentiableOn.const_add (a 0) ?_).mono hSU
    refine differentiableOn_tsum_of_summable_norm summable_geometric_two (fun k z hz => ?_) hU
      (fun k z hz => norm_borelRittTerm_le' a k hz.1.le)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [hz.1.out])
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold borelRittTerm
    refine (differentiableAt_const _).mul ((differentiableAt_inv hz0).pow _) |>.mul ?_
    refine (differentiableAt_const _).sub (DifferentiableAt.cexp ?_)
    exact ((differentiableAt_const _).mul
      (differentiableAt_id.cpow (differentiableAt_const _) hz.2)).neg
  · -- the expansion
    have hev : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 S, 1 ≤ ‖z‖ :=
      (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)).filter_mono inf_le_left
    intro N
    rcases N with _ | M
    · refine IsBigO.of_bound (‖a 0‖ + 2) ?_
      filter_upwards [hev] with z hz
      simp only [range_zero, sum_empty, sub_zero, pow_zero, norm_one, mul_one]
      refine (norm_add_le _ _).trans ?_
      have := tsum_of_norm_bounded hasSum_geometric_two fun k => norm_borelRittTerm_le' a k hz
      linarith
    · -- constants for the exponentially small terms
      set K : ℝ := ∑ k ∈ range (M + 1), ‖a (k + 1)‖ *
        ((4 * (M + 1)).factorial / (borelRittWeight a (k + 1) / 2) ^ (4 * (M + 1))) +
          ‖a (M + 1)‖ + 2
      refine IsBigO.of_bound K ?_
      filter_upwards [hev] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hzp : 0 < ‖z‖ := by linarith
      have hsplit := (hsum z hz).sum_add_tsum_nat_add (M + 1)
      have heq : a 0 + ∑' k, borelRittTerm a k z - ∑ n ∈ range (M + 1), z⁻¹ ^ n • a n =
          ∑ k ∈ range (M + 1), (borelRittTerm a k z - z⁻¹ ^ (k + 1) * a (k + 1)) +
            z⁻¹ ^ (M + 1) * a (M + 1) + ∑' k, borelRittTerm a (k + (M + 1)) z := by
        have e1 : ∑ n ∈ range (M + 1), z⁻¹ ^ n • a n =
            a 0 + ∑ k ∈ range M, z⁻¹ ^ (k + 1) * a (k + 1) := by
          rw [Finset.sum_range_succ']; simp [add_comm]
        have e2 : ∑ k ∈ range (M + 1), (borelRittTerm a k z - z⁻¹ ^ (k + 1) * a (k + 1)) =
            ∑ k ∈ range (M + 1), borelRittTerm a k z -
              (∑ k ∈ range M, z⁻¹ ^ (k + 1) * a (k + 1) + z⁻¹ ^ (M + 1) * a (M + 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_range_succ (fun k => z⁻¹ ^ (k + 1) * a (k + 1))]
        rw [e1, e2, ← hsplit]
        ring
      show ‖a 0 + ∑' k, borelRittTerm a k z - ∑ n ∈ range (M + 1), z⁻¹ ^ n • a n‖ ≤
        K * ‖z⁻¹ ^ (M + 1)‖
      rw [heq, norm_pow, norm_inv]
      set X : ℝ := (‖z‖ ^ (M + 1))⁻¹ with hX
      have hX' : ‖z‖⁻¹ ^ (M + 1) = X := by rw [inv_pow]
      rw [hX']
      -- the three pieces
      have h1 : ‖∑ k ∈ range (M + 1), (borelRittTerm a k z - z⁻¹ ^ (k + 1) * a (k + 1))‖ ≤
          (∑ k ∈ range (M + 1), ‖a (k + 1)‖ *
            ((4 * (M + 1)).factorial / (borelRittWeight a (k + 1) / 2) ^ (4 * (M + 1)))) * X := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have he : borelRittTerm a k z - z⁻¹ ^ (k + 1) * a (k + 1) = -(a (k + 1) *
            z⁻¹ ^ (k + 1) * exp (-((borelRittWeight a (k + 1) : ℂ) * z ^ (1 / 4 : ℂ)))) := by
          unfold borelRittTerm; ring
        rw [he, norm_neg, norm_mul, norm_mul, norm_pow, norm_inv]
        have hpow : (‖z‖⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz)
        have hexp := (norm_exp_neg_weight_le a (k + 1) hz0).trans
          (exp_neg_rpow_quarter_le (c := borelRittWeight a (k + 1) / 2)
            (by have := borelRittWeight_pos a (k + 1); positivity) hzp (M + 1))
        calc ‖a (k + 1)‖ * ‖z‖⁻¹ ^ (k + 1) *
              ‖exp (-((borelRittWeight a (k + 1) : ℂ) * z ^ (1 / 4 : ℂ)))‖
            ≤ ‖a (k + 1)‖ * 1 * ((4 * (M + 1)).factorial / (borelRittWeight a (k + 1) / 2) ^
              (4 * (M + 1)) * (‖z‖ ^ (M + 1))⁻¹) := by gcongr
          _ = _ := by rw [hX]; ring
      have h2 : ‖z⁻¹ ^ (M + 1) * a (M + 1)‖ = ‖a (M + 1)‖ * X := by
        rw [norm_mul, norm_pow, norm_inv, hX, inv_pow, mul_comm]
      have h3 : ‖∑' k, borelRittTerm a (k + (M + 1)) z‖ ≤ 2 * X := by
        refine tsum_of_norm_bounded (hasSum_geometric_two.mul_right X) fun k => ?_
        refine (norm_borelRittTerm_le a _ hz).trans ?_
        have hq : ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ := by
          calc ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
            _ = ‖z‖ := Real.rpow_one _
        have hk : ‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + (M + 1) + 1))⁻¹ ≤ X := by
          calc ‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + (M + 1) + 1))⁻¹
              ≤ ‖z‖ * (‖z‖ ^ (k + (M + 1) + 1))⁻¹ := by gcongr
            _ = (‖z‖ ^ (k + (M + 1)))⁻¹ := by rw [pow_succ]; field_simp
            _ ≤ X := by
                rw [hX]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz (by omega))
        calc (1 / 2 : ℝ) ^ (k + (M + 1)) * (‖z‖ ^ (1 / 4 : ℝ) * (‖z‖ ^ (k + (M + 1) + 1))⁻¹)
            ≤ (1 / 2) ^ k * X :=
              mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hk
                (by positivity) (by positivity)
          _ = _ := by ring
      calc _ ≤ ‖∑ k ∈ range (M + 1), (borelRittTerm a k z - z⁻¹ ^ (k + 1) * a (k + 1))‖ +
            ‖z⁻¹ ^ (M + 1) * a (M + 1)‖ + ‖∑' k, borelRittTerm a (k + (M + 1)) z‖ :=
            norm_add₃_le
        _ ≤ _ := by rw [h2]; nlinarith

/-- DLMF §2.1(iii): for any coefficients `aₛ` and any open sector `|ph z| < θ` (`0 < θ ≤ π`)
there is a function analytic in `{|z| > 1, |ph z| < θ}` with the Poincaré expansion `∑ aₛ z⁻ˢ`
there (Borel–Ritt); adding `c e^{-z}`-type null terms (2.1.17) gives infinitely many. -/
@[dlmf 2.1.iii]
theorem exists_hasPoincareExpansion_sector (a : ℕ → ℂ) {θ : ℝ} (_hθ : 0 < θ) (hθπ : θ ≤ π) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 1 < ‖z‖ ∧ |arg z| < θ} ∧
      HasPoincareExpansion {z | 1 < ‖z‖ ∧ |arg z| < θ} a f :=
  exists_hasPoincareExpansion_sector' a hθπ

/-! ### §2.1(iv): uniform expansions -/

/-- DLMF 2.1.18 and §2.1(iv): the uniform expansion `f(u, x) ~ ∑ aₛ(u) x⁻ˢ` means that for each
`n` the quantity `|xⁿ (f(u, x) - ∑_{s<n} aₛ(u) x⁻ˢ)|` is bounded as `x → ∞` in `𝐗`, uniformly
for `u ∈ 𝐔`: there are `C` and `R` with the bound `C` for all `u ∈ 𝐔` and `x ∈ 𝐗`, `|x| ≥ R`. -/
@[dlmf 2.1.E18, dlmf 2.1.iv]
theorem hasUniformPoincareExpansion_iff {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set ι} {X : Set 𝕜} {a : ℕ → ι → E}
    {f : ι → 𝕜 → E} :
    HasUniformPoincareExpansion U X a f ↔ ∀ n : ℕ, ∃ C R : ℝ, ∀ u ∈ U, ∀ x ∈ X, R ≤ ‖x‖ →
      ‖x ^ n • (f u x - ∑ s ∈ range n, x⁻¹ ^ s • a s u)‖ ≤ C := by
  let l := 𝓟 U ×ˢ (cobounded 𝕜 ⊓ 𝓟 X)
  have hb := (hasBasis_principal U).prod ((hasBasis_cobounded_norm (E := 𝕜)).inf_principal X)
  have hev (P : ι × 𝕜 → Prop) : (∀ᶠ p in l, P p) ↔
      ∃ R : ℝ, ∀ u ∈ U, ∀ x ∈ X, R ≤ ‖x‖ → P (u, x) := by
    rw [hb.eventually_iff]
    simp only [and_true, true_and]
    constructor
    · rintro ⟨⟨_, R⟩, h⟩
      exact ⟨R, fun u hu x hx hRx => h ⟨hu, hRx, hx⟩⟩
    · rintro ⟨R, h⟩
      exact ⟨((), R), fun p hp => h p.1 hp.1 p.2 hp.2.2 hp.2.1⟩
  constructor
  · intro h n
    obtain ⟨C, hC⟩ := (h n).bound
    obtain ⟨R, hR⟩ := (hev _).mp hC
    refine ⟨C, max R 1, fun u hu x hx hRx => ?_⟩
    have hn : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hRx))
    have he := hR u hu x hx ((le_max_left R 1).trans hRx)
    rw [norm_smul, norm_pow]
    calc ‖x‖ ^ n * ‖f u x - ∑ s ∈ range n, x⁻¹ ^ s • a s u‖ ≤
        ‖x‖ ^ n * (C * ‖x⁻¹ ^ n‖) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = C := by rw [norm_pow, norm_inv, inv_pow]; field_simp [norm_ne_zero_iff.mpr hn]
  · intro h n
    obtain ⟨C, R, hR⟩ := h n
    apply isBigO_iff.mpr
    refine ⟨C, (hev _).mpr ⟨max R 1, fun u hu x hx hRx => ?_⟩⟩
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hRx)
    have he := hR u hu x hx ((le_max_left R 1).trans hRx)
    rw [norm_smul, norm_pow] at he
    rw [norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx0 n)]
    simpa only [mul_comm] using he

/-! ### §2.1(v): generalized asymptotic expansions -/

/-- DLMF §2.1(v): a generalized asymptotic expansion may converge without its sum being the
function represented: `0 ∼ e^{-x} + 0 + 0 + ⋯; {x⁻ˢ}` as `x → +∞`, while the series sums to
`e^{-x} ≠ 0`. -/
@[dlmf 2.1.v]
theorem hasGeneralizedAsymptoticExpansion_convergent_ne :
    HasGeneralizedAsymptoticExpansion atTop (fun n (x : ℝ) => x ^ (-(n : ℝ)))
      (fun s x => if s = 0 then Real.exp (-x) else 0) (fun _ => 0) ∧
      ∀ x : ℝ, HasSum (fun s => if s = 0 then Real.exp (-x) else 0) (Real.exp (-x)) ∧
        Real.exp (-x) ≠ 0 := by
  refine ⟨⟨by simpa using isAsymptoticScale_rpow_neg 0, fun n => ?_⟩, fun x =>
    ⟨hasSum_ite_eq 0 _, (Real.exp_pos _).ne'⟩⟩
  rcases n with _ | n
  · exact (isBigO_zero _ _).congr_left fun x => by simp
  · have h : (fun x : ℝ => (0 : ℝ) - ∑ s ∈ range (n + 1), if s = 0 then Real.exp (-x) else 0)
        = fun x => -Real.exp (-x) := by
      funext x; simp [sum_ite_eq']
    rw [h, isBigO_neg_left]
    exact (isLittleO_exp_neg_mul_rpow_atTop one_pos _).isBigO.congr_left fun x => by
      simp

end DLMF.AsymptoticApproximations
