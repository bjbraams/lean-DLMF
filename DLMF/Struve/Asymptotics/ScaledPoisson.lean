/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Functions
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import DLMF.Core.Basic
import DLMF.Struve.Poisson
import DLMFMathlib.Analysis.Asymptotics.LaplaceMinimum
import Mathlib.Analysis.Calculus.LHopital
import DLMF.Bessel.Elementary
import Mathlib.CategoryTheory.Category.Basic

/-!
# Poisson saddle comparison for scaled modified Struve functions

For a positive real scale `λ`, the positive Poisson integral has one interior quadratic
minimum, while its negative counterpart is separated from that minimum by a positive
phase gap. Complex-sector Laplace asymptotics therefore give the quotient form of
DLMF 11.6.9, uniformly as the complex order tends to infinity in a closed right sector.
Only local quadratic phase equivalents and one integrable Poisson weight are needed;
no large-order Bessel expansion enters the comparison.

## Main results

* `tendsto_struveL_div_besselI_scaled`: the quotient tends to one in a norm-real-part sector.
* `struveL_scaled_equiv`: the principal-sector equivalent of DLMF 11.6.9.
-/

public noncomputable section

open Filter Set MeasureTheory Asymptotics Complex DLMF.Core DLMF.Bessel
open scoped Real Topology

namespace DLMF.Struve

/-- The Poisson phase `P(u) = -λu - log(1 - u²)` with `λ = 2a/(1 - a²)` lies above its value at
the saddle `a ∈ (0, 1)` by at least `(u - a)²/(1 - a²)` on `(-1, 1)`. -/
private theorem poissonPhase_gap {lam a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam = 2 * a / (1 - a ^ 2)) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    (u - a) ^ 2 / (1 - a ^ 2) ≤
      (-lam * u - Real.log (1 - u ^ 2)) - (-lam * a - Real.log (1 - a ^ 2)) := by
  have hba : 0 < 1 - a ^ 2 := by nlinarith
  have hbu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h := Real.log_le_sub_one_of_pos (div_pos hbu hba)
  rw [Real.log_div hbu.ne' hba.ne'] at h
  have he : (1 - u ^ 2) / (1 - a ^ 2) - 1 = -(u ^ 2 - a ^ 2) / (1 - a ^ 2) := by
    field_simp
    ring
  rw [he] at h
  have he' : (u - a) ^ 2 / (1 - a ^ 2) = -lam * (u - a) + (u ^ 2 - a ^ 2) / (1 - a ^ 2) := by
    rw [hlam]
    field_simp [hba.ne']
    ring
  rw [neg_div] at h
  nlinarith [he']

/-- The Poisson phase has the quadratic local behaviour
`P(u) - P(a) ~ (1 + a²)/(1 - a²)² (u - a)²` at its saddle `a`, by l'Hôpital's rule. -/
private theorem tendsto_poissonPhase_div_sq {lam a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam = 2 * a / (1 - a ^ 2)) :
    Tendsto (fun u : ℝ =>
      ((-lam * u - Real.log (1 - u ^ 2)) - (-lam * a - Real.log (1 - a ^ 2))) / (u - a) ^ 2)
      (𝓝[≠] a) (𝓝 ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) := by
  let P (u : ℝ) := -lam * u - Real.log (1 - u ^ 2)
  have hba : 0 < 1 - a ^ 2 := by nlinarith
  have hbase (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
    nlinarith [hu.1, hu.2]
  have hder (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt P (-lam + 2 * u / (1 - u ^ 2)) u := by
    have h := ((hasDerivAt_id u).const_mul (-lam)).fun_sub
      (((hasDerivAt_const u 1).fun_sub ((hasDerivAt_id u).fun_pow 2)).log (hbase u hu).ne')
    simpa only [P, Pi.sub_apply, Pi.pow_apply, id_eq, mul_one, pow_one,
      Nat.cast_ofNat, Nat.reduceSub, zero_sub, neg_div, sub_neg_eq_add] using h
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have hevent : ∀ᶠ u in 𝓝[≠] a, u ∈ Ioo (-1 : ℝ) 1 ∧ u ≠ a :=
    Filter.Eventually.and
      (Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ)) (Ioo_mem_nhds ha.1 ha.2))
      self_mem_nhdsWithin
  have hfa : Tendsto (fun u => P u - P a) (𝓝[≠] a) (𝓝 0) := by
    have h := ((hder a ha).continuousAt.tendsto.sub_const (P a)).mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))
    rw [sub_self] at h
    exact h
  have hga : Tendsto (fun u : ℝ => (u - a) ^ 2) (𝓝[≠] a) (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ => (u - a) ^ 2) := by fun_prop
    have h := (hcont.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    simpa only [id_eq, sub_self, zero_pow two_ne_zero] using h
  have hdiv : Tendsto (fun u : ℝ => (-lam + 2 * u / (1 - u ^ 2)) / (2 * (u - a)))
      (𝓝[≠] a) (𝓝 ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) := by
    have hcont : ContinuousAt (fun u : ℝ => (1 + u * a) / ((1 - u ^ 2) * (1 - a ^ 2))) a := by
      fun_prop (disch := positivity)
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    have he : (1 + a * a) / ((1 - a ^ 2) * (1 - a ^ 2)) =
        (1 + a ^ 2) / (1 - a ^ 2) ^ 2 := by ring
    rw [he] at h
    apply h.congr'
    filter_upwards [hevent] with u hu
    rw [hlam]
    field_simp [(hbase u hu.1).ne', sub_ne_zero.mpr hu.2, hba.ne']
    ring
  exact HasDerivAt.lhopital_zero_nhdsNE
    (hevent.mono fun u hu => (hder u hu.1).sub_const (P a))
    (Eventually.of_forall fun u => by
      simpa only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, mul_one]
        using ((hasDerivAt_id u).sub_const a).fun_pow 2)
    (hevent.mono fun u hu => mul_ne_zero two_ne_zero (sub_ne_zero.mpr hu.2))
    hfa hga hdiv

/-- The value of the Poisson phase at its saddle `a ∈ (0, 1)` is negative. -/
private theorem poissonPhase_saddle_neg {lam a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam = 2 * a / (1 - a ^ 2)) :
    -lam * a - Real.log (1 - a ^ 2) < 0 := by
  have hba : 0 < 1 - a ^ 2 := by nlinarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hba)
  rw [Real.log_inv] at h
  have he : (1 - a ^ 2)⁻¹ - 1 = a ^ 2 / (1 - a ^ 2) := by field_simp; ring
  rw [he] at h
  have he' : lam * a = 2 * (a ^ 2 / (1 - a ^ 2)) := by rw [hlam]; ring
  have hpos : 0 < a ^ 2 / (1 - a ^ 2) := div_pos (sq_pos_of_pos ha0) hba
  linarith [he']

/-- The Laplace-damped Poisson weight `exp(-(σu - log(1 - u²) - level)/2) (1 - u²)^{-1/2}` is
integrable on `(-1, 1)`: it is the continuous function `exp(level/2 - σu/2)`. -/
private theorem integrableOn_poissonWeight (σ level : ℝ) :
    IntegrableOn (fun u : ℝ =>
      Real.exp (-(1 / 2) * (σ * u - Real.log (1 - u ^ 2) - level)) •
        (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ)) (Ioo (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable (fun u : ℝ =>
      (Real.exp (level / 2 - σ * u / 2) : ℂ)) volume (-1) 1 :=
    (by fun_prop : Continuous (fun u : ℝ =>
      (Real.exp (level / 2 - σ * u / 2) : ℂ))).intervalIntegrable _ _
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hi).congr_fun ?_ measurableSet_Ioo
  intro u hu
  have hb : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hb
  have he : -(1 / 2) * (σ * u - Real.log (1 - u ^ 2) - level) =
      (level / 2 - σ * u / 2) + Real.log (Real.sqrt (1 - u ^ 2)) := by
    rw [Real.log_sqrt hb.le]
    ring
  dsimp only
  rw [he, Real.exp_add, Real.exp_log hs, Complex.real_smul,← ofReal_mul]
  congr 1
  field_simp

/-- Every positive scale `λ` is `2a/(1 - a²)` for a saddle `a ∈ (0, 1)`. -/
private theorem exists_poissonSaddle {lam : ℝ} (hlam : 0 < lam) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ lam = 2 * a / (1 - a ^ 2) := by
  let s := Real.sqrt (1 + lam ^ 2)
  have hs : s ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : 0 < 1 + s := by positivity
  let a := lam / (1 + s)
  have ha0 : 0 < a := div_pos hlam hden
  have ha1 : a < 1 := by
    apply (div_lt_one hden).mpr
    nlinarith [hs]
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  refine ⟨a, ha0, ha1, ?_⟩
  rw [eq_div_iff hb.ne']
  dsimp only [a]
  field_simp
  have h := congrArg (fun x : ℝ => lam * x) hs
  nlinarith [h]

/-- Laplace's method at a single interior quadratic minimum `a ∈ (0, 1)` of a phase `P` on
`(-1, 1)`, with the Poisson amplitude `(1 - u²)^{-1/2}`. -/
private theorem tendsto_poissonLead {P : ℝ → ℝ} {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ : 0 < δ) (hgap : ∀ u ∈ Ioo (-1 : ℝ) 1, (u - a) ^ 2 / (1 - a ^ 2) ≤ P u - P a)
    (hquad : Tendsto (fun u : ℝ => (P u - P a) / (u - a) ^ 2) (𝓝[≠] a)
      (𝓝 ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)))
    (hPm : AEStronglyMeasurable P (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hint : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2) * (P u - P a)) •
      (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ)) (Ioo (-1 : ℝ) 1)) :
    Tendsto (fun ν : ℂ => ν ^ (1 / 2 : ℂ) * ∫ u in Ioo (-1 : ℝ) 1,
        exp (-ν * (P u - P a)) * (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ))
      (sectorAtTop δ)
      (𝓝 ((Real.sqrt (2 * Real.pi / (2 * (1 + a ^ 2) / (1 - a ^ 2) ^ 2)) : ℂ) *
        (((Real.sqrt (1 - a ^ 2))⁻¹ : ℝ) : ℂ))) := by
  let q (u : ℝ) : ℂ := ((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ)
  let c := 2 * (1 + a ^ 2) / (1 - a ^ 2) ^ 2
  have hba : 0 < 1 - a ^ 2 := by nlinarith
  have hc : 0 < c := by positivity
  have hqcont : ContinuousAt q a := by
    dsimp only [q]
    fun_prop (disch := positivity)
  have hphase : Tendsto (fun u : ℝ => (P u - P a) / (u - a) ^ 2)
      (𝓝[≠] a) (𝓝 (c / 2)) := by
    have he : c / 2 = (1 + a ^ 2) / (1 - a ^ 2) ^ 2 := by dsimp only [c]; ring
    rw [he]
    exact hquad
  have ht : Function.Injective (fun _ : Unit => a) := fun i j _ => Subsingleton.elim i j
  have h := tendsto_cpow_half_smul_integral_cexp_of_finite_minima
    measurableSet_Ioo hPm (fun _ : Unit => a) ht
    (fun _ => Ioo_mem_nhds (by linarith : (-1 : ℝ) < a) ha1)
    (fun _ => c) (fun _ => hc) (P a) (1 / 2) (fun _ => hphase) (fun _ => hqcont)
    (fun ρ hρ => ?_) hint hδ
  · simpa only [Fintype.sum_unique, smul_eq_mul] using h
  · refine ⟨ρ ^ 2 / (1 - a ^ 2), by positivity, fun u hu hfar => ?_⟩
    have hsq : ρ ^ 2 ≤ (u - a) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ hρ.le (abs_nonneg (u - a))).mpr (hfar ())
    exact (div_le_div_of_nonneg_right hsq hba.le).trans (hgap u hu)

/-- A Laplace integral over `(0, 1)` whose phase stays a fixed amount above the negative level
`level` is `o(|ν|^{-1/2})` in a right sector. -/
private theorem tendsto_poissonTail {Q : ℝ → ℝ} {level δ : ℝ} (hlevel : level < 0)
    (hδ : 0 < δ) (hQm : AEStronglyMeasurable Q (volume.restrict (Ioo (0 : ℝ) 1)))
    (hgapQ : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), -level ≤ Q u - level)
    (hint : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2) * (Q u - level)) •
      (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ)) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun ν : ℂ => ν ^ (1 / 2 : ℂ) * ∫ u in Ioo (0 : ℝ) 1,
        exp (-ν * (Q u - level)) * (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ))
      (sectorAtTop δ) (𝓝 0) := by
  have htailreal : Tendsto (fun ν : ℂ => ‖ν‖ ^ (1 / 2 : ℝ) • ∫ u in Ioo (0 : ℝ) 1,
      exp (-ν * (Q u - level)) * (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ))
      (sectorAtTop δ) (𝓝 0) := by
    have h := tendsto_norm_rpow_smul_integral_cexp_of_phase_gap volume
      (hQm.sub (aestronglyMeasurable_const (b := level))) (neg_pos.mpr hlevel) hδ hgapQ
      hint (s := 1 / 2)
    simpa only [Pi.sub_apply, ofReal_sub, smul_eq_mul] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp htailreal).congr
  intro ν
  rw [norm_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ν) _)]
  have he := norm_cpow_real ν (1 / 2 : ℝ)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, he]

/-- Pulling the saddle level out of the shifted Poisson integrand:
`exp(-ν(σu - log(1 - u²) - level)) (1 - u²)^{-1/2} = exp(ν level) exp(-σνu) (1 - u²)^{ν-1/2}`. -/
private theorem poissonIntegrand_eq (ν : ℂ) (σ level u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    exp (-ν * (σ * u - Real.log (1 - u ^ 2) - level)) *
        (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ) =
      exp (ν * level) * (exp (-(σ * ν) * u) * (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2)) := by
  have hb : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hb0 : ((1 - u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hbase : 1 - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hbase]
  have hroot : ((1 - u ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (1 - u ^ 2) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hb.le]
    norm_num
  have hq' : (((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ) : ℂ) =
      (((1 - u ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [hroot]
    exact ofReal_inv _
  have hA : exp (-ν * (σ * u - Real.log (1 - u ^ 2) - level)) =
      exp (ν * level) * exp (-(σ * ν) * u) * ((1 - u ^ 2 : ℝ) : ℂ) ^ ν := by
    rw [cpow_def_of_ne_zero hb0,← ofReal_log hb.le,← exp_add,← exp_add]
    congr 1
    ring
  rw [hq', hA, cpow_sub ν (1 / 2 : ℂ) hb0]
  ring

/-- Poisson's integral for `I_ν(λν)` is eventually nonzero in a right sector, and the
half-range integral of `M_ν(λν)` is negligible against it, for `λ = 2a/(1 - a²)`. -/
private theorem poissonData {lam a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam = 2 * a / (1 - a ^ 2)) (hδ : 0 < δ) :
    (∀ᶠ ν in sectorAtTop δ,
      (∫ u in Ioo (-1 : ℝ) 1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * exp ((lam * ν) * u)) ≠ 0) ∧
    Tendsto (fun ν : ℂ =>
      (∫ u in Ioo (0 : ℝ) 1, exp (-(lam * ν) * u) * (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2)) /
      (∫ u in Ioo (-1 : ℝ) 1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * exp ((lam * ν) * u)))
      (sectorAtTop δ) (𝓝 0) := by
  let P (u : ℝ) := -lam * u - Real.log (1 - u ^ 2)
  let Q (u : ℝ) := lam * u - Real.log (1 - u ^ 2)
  let q (u : ℝ) : ℂ := ((Real.sqrt (1 - u ^ 2))⁻¹ : ℝ)
  have hba : 0 < 1 - a ^ 2 := by nlinarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlevel : P a < 0 := poissonPhase_saddle_neg ha0 ha1 hlam
  have hPm : AEStronglyMeasurable P (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    dsimp only [P]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ioo (0 : ℝ) 1)) := by
    dsimp only [Q]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hC : 0 < Real.sqrt (2 * Real.pi / (2 * (1 + a ^ 2) / (1 - a ^ 2) ^ 2)) *
      (Real.sqrt (1 - a ^ 2))⁻¹ := by positivity
  let C : ℂ := (Real.sqrt (2 * Real.pi / (2 * (1 + a ^ 2) / (1 - a ^ 2) ^ 2)) : ℂ) * q a
  have hC0 : C ≠ 0 := by
    simpa only [C, q,← ofReal_mul, ofReal_ne_zero] using hC.ne'
  have hlead : Tendsto (fun ν : ℂ => ν ^ (1 / 2 : ℂ)*
      ∫ u in Ioo (-1 : ℝ) 1, exp (-ν * (P u - P a)) * q u)
      (sectorAtTop δ) (𝓝 C) :=
    tendsto_poissonLead ha0 ha1 hδ (fun u hu => poissonPhase_gap ha0 ha1 hlam hu)
      (tendsto_poissonPhase_div_sq ha0 ha1 hlam) hPm (integrableOn_poissonWeight (-lam) (P a))
  have hgapQ : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), -P a ≤ Q u - P a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hlog : Real.log (1 - u ^ 2) ≤ 0 := Real.log_nonpos hb.le (by nlinarith [sq_nonneg u])
    dsimp only [Q, P]
    nlinarith [mul_pos hlam0 hu.1]
  have htail : Tendsto (fun ν : ℂ => ν ^ (1 / 2 : ℂ)*
      ∫ u in Ioo (0 : ℝ) 1, exp (-ν * (Q u - P a)) * q u)
      (sectorAtTop δ) (𝓝 0) :=
    tendsto_poissonTail hlevel hδ hQm hgapQ
      ((integrableOn_poissonWeight lam (P a)).mono_set (Ioo_subset_Ioo_left (by norm_num)))
  have hnum (ν : ℂ) : (∫ u in Ioo (0 : ℝ) 1, exp (-ν * (Q u - P a)) * q u) =
      exp (ν * P a)*∫ u in Ioo (0 : ℝ) 1,
        exp (-(lam * ν) * u) * (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h := poissonIntegrand_eq ν lam (P a) u ⟨by linarith [hu.1], hu.2⟩
    simpa only [Q, ofReal_mul, ofReal_sub] using h
  have hden (ν : ℂ) : (∫ u in Ioo (-1 : ℝ) 1, exp (-ν * (P u - P a)) * q u) =
      exp (ν * P a)*∫ u in Ioo (-1 : ℝ) 1,
        (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * exp ((lam * ν) * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h := poissonIntegrand_eq ν (-lam) (P a) u hu
    simpa only [P, ofReal_neg, ofReal_mul, ofReal_sub, neg_mul, mul_neg, neg_neg,
      mul_comm] using h
  have hJnonzero : ∀ᶠ ν in sectorAtTop δ,
      (∫ u in Ioo (-1 : ℝ) 1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * exp ((lam * ν) * u)) ≠ 0 := by
    filter_upwards [hlead.eventually (eventually_ne_nhds hC0)] with ν hν
    intro hJ
    apply hν
    rw [hden ν, hJ, mul_zero, mul_zero]
  refine ⟨hJnonzero, ?_⟩
  have hratio := htail.div hlead hC0
  rw [zero_div] at hratio
  apply hratio.congr'
  refine eventually_sectorAtTop (R := 1) fun ν hn _ => ?_
  have hν0 : ν ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖ν‖)
  have hνp : ν ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hν0)
  simp only [Pi.div_apply]
  rw [hnum ν, hden ν, mul_div_mul_left _ _ hνp,
    mul_div_mul_left _ _ (exp_ne_zero (ν * P a))]

/-- For a positive real scale, `L_ν(λν) / I_ν(λν)` tends to one as the order tends to
infinity with `δ ‖ν‖ ≤ Re ν`, where `δ > 0`. This quotient form of DLMF 11.6.9 follows
from the single quadratic saddle in Poisson's integral and an exponentially small tail. -/
theorem tendsto_struveL_div_besselI_scaled {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    Tendsto (fun ν : ℂ => struveL ν (lam * ν) / DLMF.Bessel.besselI ν (lam * ν))
      (sectorAtTop δ) (𝓝 1) := by
  obtain ⟨a, ha0, ha1, hcrit⟩ := exists_poissonSaddle hlam
  obtain ⟨hJne, hraw⟩ := poissonData ha0 ha1 hcrit hδ
  have h := (hraw.const_mul (-2 : ℂ)).add_const 1
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [hJne, eventually_sectorAtTop (R := 1 / δ)
    (p := fun ν => 1 ≤ ν.re) (fun ν hn hs => by
      have h := (div_le_iff₀ hδ).mp hn
      nlinarith [h])] with ν hJ hν
  have horder : -1 / 2 < ν.re := by linarith
  let z : ℂ := lam * ν
  have hzre : 0 < z.re := by
    dsimp only [z]
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hlam (by linarith)
  have hz : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hzre)
  let A : ℂ := (z / 2) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2))
  let J : ℂ := ∫ u in Ioo (-1 : ℝ) 1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * exp (z * u)
  let H : ℂ := ∫ u in Ioo (0 : ℝ) 1, exp (-z * u) * (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2)
  have hA : A ≠ 0 := by
    refine div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
      (div_ne_zero (slitPlane_ne_zero hz) two_ne_zero))) (mul_ne_zero ?_ ?_)
    · exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    · apply Gamma_ne_zero_of_re_pos
      norm_num
      linarith
  have hJ' : J ≠ 0 := hJ
  have hI : DLMF.Bessel.besselI ν z = A * J := by
    have h := DLMF.Bessel.besselI_eq_poisson_integral horder hz
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at h
    exact h
  have hM : struveM ν z = (-2 * A) * H := by
    have h := struveM_eq_poisson horder hz
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
    simpa only [A, mul_div_assoc] using h
  have hL : struveL ν z = (-2 * A) * H + A * J := by
    dsimp only [struveM] at hM
    rw [hI] at hM
    linear_combination hM
  have heq : (-2 : ℂ) * (H / J) + 1 = ((-2 * A) * H + A * J) / (A * J) := by
    field_simp [hA, hJ']
  rw [hL, hI]
  exact heq


/-- Identity under the stated parameter and domain assumptions: `(fun ν : ℂ => struveL ν (lam*ν))
~[sector (π/2-δ)] (fun ν => besselI ν (lam*ν))`. -/
@[dlmf 11.6.E9]
theorem struveL_scaled_equiv {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) :
    (fun ν : ℂ => struveL ν (lam * ν)) ~[sector (π / 2 - δ)] (fun ν => besselI ν (lam * ν)) := by
  apply isEquivalent_of_tendsto_one
  have hsin : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  apply (tendsto_struveL_div_besselI_scaled hlam hsin).mono_left
  rw [sector, sectorAtTop]
  apply inf_le_inf le_rfl
  apply principal_mono.mpr
  intro z hz
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (arg z))
    (by linarith [Real.pi_pos] : π / 2 - δ ≤ π) hz.2
  rw [Real.cos_abs, Real.cos_pi_div_two_sub] at hcos
  calc
    _ = ‖z‖ * Real.sin δ := mul_comm _ _
    _ ≤ ‖z‖ * Real.cos (arg z) := mul_le_mul_of_nonneg_left hcos (norm_nonneg z)
    _ = z.re := norm_mul_cos_arg z

end DLMF.Struve
