/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Bessel.Basic.AnalyticFamilies
public import DLMF.Core.Basic
public import DLMF.Hypergeometric.Basic.Pochhammer
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMF.Bessel.Asymptotics.RightHalfPlane
import DLMF.Core.SectorLimits
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Logarithmic
public import DLMF.Confluent.TricomiRotated

/-!
# Full lifted-sector Bessel asymptotics

Temme, *Special Functions* (1996), §9.7, (9.49)–(9.55), synopsis TEM-09-09.
The logarithmic variable preserves continuation beyond the principal cut. The Hankel sectors
are centered at `±π/2`; principal-log bridges retain the integer-order limiting definitions.
The full right-sector modified first-kind expansion follows from the Euler–Kummer expansion.
Reflection in the order contributes a second-kind correction smaller than every algebraic scale.
Half-turn continuation then supplies the full Macdonald expansion on the logarithmic sector
of half-angle `3π/2`, using a finite cover by principal and right-shifted sectors.
Quarter-turn connections supply both Hankel expansions on their full continued sectors.
Their finite cosine and sine combinations give absolute remainder envelopes for J and Y.
-/

public noncomputable section
open Complex Filter Asymptotics DLMF.Core DLMF.Hypergeometric
open scoped Real Nat Topology
namespace DLMF.Bessel

/-- The classical Hankel coefficient `a_n(ν)`, Temme (9.49)–(9.55), TEM-09-09. -/
@[expose]
def largeArgumentCoefficient (ν : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * pochhammer (ν + 1 / 2) n * pochhammer (1 / 2 - ν) n /
    (2 ^ n * n.factorial)

/-- The defining Pochhammer formula for the classical Hankel coefficients,
Temme (9.49)–(9.55), TEM-09-09. -/
theorem largeArgumentCoefficient_def (ν : ℂ) (n : ℕ) :
    largeArgumentCoefficient ν n =
      (-1 : ℂ) ^ n * pochhammer (ν + 1 / 2) n * pochhammer (1 / 2 - ν) n /
        (2 ^ n * n.factorial) := rfl

/-- Initial Hankel coefficient, Temme (9.49), synopsis TEM-09-09. -/
@[simp] theorem largeArgumentCoefficient_zero (ν : ℂ) : largeArgumentCoefficient ν 0 = 1 := by
  simp [largeArgumentCoefficient, pochhammer]

/-- The coefficient recurrence, Temme (9.49), synopsis TEM-09-09. -/
theorem largeArgumentCoefficient_succ (ν : ℂ) (n : ℕ) :
    largeArgumentCoefficient ν (n + 1) =
      (4 * ν ^ 2 - (2 * n + 1) ^ 2) /
        (8 * (n + 1)) * largeArgumentCoefficient ν n := by
  simp only [largeArgumentCoefficient, DLMF.Hypergeometric.pochhammer_succ,
    pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The actual finite lifted Hankel expansion, with the same phase for both choices.
Olver, Chapter 7, §5, pp. 239–241, synopsis O-7.07. -/
@[expose]
def hankelOnLogPartialSum (ν : ℂ) (first : Bool) (N : ℕ) (w : ℂ) : ℂ :=
  let sign : ℂ := if first then 1 else -1
  (Real.sqrt (2 / π) : ℂ) * exp (-w / 2 + sign * I * (exp w - ν * π / 2 - π / 4)) *
    ∑ k ∈ Finset.range N, (sign * I) ^ k * largeArgumentCoefficient ν k * exp (-k * w)

/-- The defining finite expansion including its complete exponential prefactor. -/
theorem hankelOnLogPartialSum_def (ν : ℂ) (first : Bool) (N : ℕ) (w : ℂ) :
    hankelOnLogPartialSum ν first N w =
      let sign : ℂ := if first then 1 else -1
      (Real.sqrt (2 / π) : ℂ) * exp (-w / 2 + sign * I * (exp w - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N,
          (sign * I) ^ k * largeArgumentCoefficient ν k * exp (-k * w) := rfl

/-- The full modified-Bessel expansion in a closed right sector follows from the Euler
integral when the real part of the order is greater than `-1/2`. -/
theorem hasAsymptoticExpansion_besselI_sector_of_neg_half_lt_re {ν : ℂ} (hνre : -1 / 2 < ν.re)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℤ)))
      (fun n => (-1 : ℂ) ^ n * largeArgumentCoefficient ν n)
      (fun z : ℂ => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-z) * besselI ν z) := by
  have ha : 0 < (ν + 1 / 2).re := by norm_num; linarith
  have hba : 0 < (2 * ν + 1 - (ν + 1 / 2)).re := by
    simp
    linarith
  have hν : ∀ k : ℕ, 1 + 2 * ν ≠ -k := by
    intro k hk
    have h := congrArg Complex.re hk
    simp at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hGa : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero fun k hk => by
    have h := congrArg Complex.re hk
    simp at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let P : ℂ → ℂ := fun z => (z / 2) ^ ν * exp (-z) * Gamma (2 * ν + 1) / Gamma (ν + 1)
  let A : ℂ → ℂ := fun z => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-z)
  have hA (z : ℂ) (hz : z ≠ 0) :
      A z * (exp z * (2 * z) ^ (-1 / 2 : ℂ) / (Real.sqrt π : ℂ)) = 1 := by
    have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hp : (2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-1 / 2 : ℂ) = 1 := by
      rw [← cpow_add _ _ (mul_ne_zero two_ne_zero hz)]
      norm_num
    dsimp only [A]
    calc
      _ = ((2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-1 / 2 : ℂ)) *
          (exp (-z) * exp z) * ((Real.sqrt π : ℂ) / (Real.sqrt π : ℂ)) := by ring
      _ = 1 := by rw [hp, ← exp_add, neg_add_cancel, exp_zero, div_self hs]; ring
  have hM :=
    DLMF.Confluent.hasAsymptoticExpansion_regularizedConfluent_sector_of_re_pos ha hba hδ
  have h := (hM.comp_tendsto (tendsto_two_mul_sectorAtTop δ)).mul_left
    (fun z => A z * P z)
  have hs := h.smul_scale (κ := fun n => Gamma (ν + 1 / 2) / (2 : ℂ) ^ n)
    (ψ := fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℤ))) (fun n => ?_)
  · apply (hs.congr' ?_).congr_coeff ?_
    · refine eventually_sectorAtTop (R := 1) fun z hz hsector => ?_
      have hz0 : z ≠ 0 := by intro he; simp only [he, norm_zero] at hz; linarith
      have hzre : 0 < z.re := lt_of_lt_of_le (mul_pos hδ (by positivity : 0 < ‖z‖)) hsector
      simp only [Function.comp_def, smul_eq_mul, A, P]
      rw [← besselI_eq_mul_regularizedConfluent_of_mem_slitPlane hν (Or.inl hzre)]
      ring
    · funext n
      simp only [smul_eq_mul, DLMF.Confluent.kummerCoeff, largeArgumentCoefficient]
      rw [show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring,
        show 1 - (ν + 1 / 2) = 1 / 2 - ν by ring]
      have hsign : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc
        _ = (Gamma (ν + 1 / 2) * (Gamma (ν + 1 / 2))⁻¹) *
            (pochhammer (ν + 1 / 2) n * pochhammer (1 / 2 - ν) n /
              (2 ^ n * (n.factorial : ℂ))) := by ring
        _ = pochhammer (ν + 1 / 2) n * pochhammer (1 / 2 - ν) n /
            (2 ^ n * (n.factorial : ℂ)) := by rw [mul_inv_cancel₀ hGa, one_mul]
        _ = ((-1 : ℂ) ^ n * (-1) ^ n) *
            (pochhammer (ν + 1 / 2) n * pochhammer (1 / 2 - ν) n /
              (2 ^ n * (n.factorial : ℂ))) := by rw [hsign, one_mul]
        _ = _ := by ring
  · refine eventually_sectorAtTop (R := 1) fun z hz _ => ?_
    have hz0 : z ≠ 0 := by intro he; simp only [he, norm_zero] at hz; linarith
    have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
    have hp : (2 * z) ^ (ν + 1 / 2 - (2 * ν + 1) - (n : ℂ)) =
        (2 * z) ^ (ν + 1 / 2 - (2 * ν + 1)) * (2 * z) ^ (-(n : ℂ)) := by
      rw [← cpow_add _ _ hz2]
      simp only [sub_eq_add_neg]
    dsimp only [Function.comp_def]
    rw [hp]
    have hmain := besselI_main_term_of_ne_zero hν hz0
    dsimp only [P]
    have heq : (A z * ((z / 2) ^ ν * exp (-z) * Gamma (2 * ν + 1) / Gamma (ν + 1))) *
        (exp (2 * z) * (2 * z) ^ (ν + 1 / 2 - (2 * ν + 1))) = Gamma (ν + 1 / 2) := by
      have he :
          (A z * ((z / 2) ^ ν * exp (-z) * Gamma (2 * ν + 1) / Gamma (ν + 1)) *
            (exp (2 * z) * (2 * z) ^ (ν + 1 / 2 - (2 * ν + 1)))) /
              Gamma (ν + 1 / 2) = 1 := by
        calc
          _ = A z * ((z / 2) ^ ν * exp (-z) * Gamma (2 * ν + 1) / Gamma (ν + 1) *
              (exp (2 * z) * (2 * z) ^ (ν + 1 / 2 - (2 * ν + 1)) /
                Gamma (ν + 1 / 2))) := by ring
          _ = _ := by rw [hmain]; exact hA z hz0
      exact (div_eq_one_iff_eq hGa).mp he
    calc
      _ = Gamma (ν + 1 / 2) * (2 * z) ^ (-(n : ℂ)) := by rw [← heq]; ring
      _ = _ := by
        rw [← Int.cast_natCast, ← Int.cast_neg, cpow_intCast, mul_zpow,
          zpow_neg, zpow_natCast]
        ring
/-- The Hankel coefficients are even in the order. -/
@[simp] theorem largeArgumentCoefficient_neg (ν : ℂ) (n : ℕ) :
    largeArgumentCoefficient (-ν) n = largeArgumentCoefficient ν n := by
  simp only [largeArgumentCoefficient, show -ν + 1 / 2 = 1 / 2 - ν by ring,
    show 1 / 2 - -ν = ν + 1 / 2 by ring]
  ring

/-- In a closed right sector, the Macdonald solution is smaller than every power after
the normalization used for the dominant modified Bessel solution. -/
theorem isLittleO_normalized_besselK_sector (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (s : ℂ) :
    (fun z : ℂ => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-z) * besselK ν z)
      =o[sectorAtTop δ] (fun z : ℂ => z ^ s) := by
  have hK := hasAsymptoticExpansion_besselK ν hδ
    (by simpa only [abs_zero] using div_pos Real.pi_pos two_pos : |(0 : ℝ)| < Real.pi / 2) 0
  have hfilter : DLMF.Confluent.rotSectorAtTop δ 0 = sectorAtTop δ := by
    simp only [DLMF.Confluent.rotSectorAtTop, ofReal_zero, zero_mul, exp_zero, mul_one]
    exact comap_id
  rw [hfilter] at hK
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_add] at hK
  rw [show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by ring] at hK
  have h := (isBigO_refl (fun z : ℂ =>
    (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-2 * z)) (sectorAtTop δ)).mul hK
  have hb : (fun z : ℂ => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) *
      exp (-z) * besselK ν z) =O[sectorAtTop δ]
        (fun z : ℂ => (Real.sqrt π : ℂ) * exp (-2 * z)) := by
    apply h.congr'
    · refine Eventually.of_forall fun z => ?_
      calc
        _ = (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) *
            (exp (-2 * z) * exp z) * besselK ν z := by ring
        _ = _ := by rw [← exp_add, show -2 * z + z = -z by ring]
    · refine eventually_sectorAtTop (R := 1) fun z hz _ => ?_
      have hz0 : z ≠ 0 := by intro he; simp only [he, norm_zero] at hz; linarith
      have hp : (2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-1 / 2 : ℂ) = 1 := by
        rw [← cpow_add _ _ (mul_ne_zero two_ne_zero hz0)]
        norm_num
      calc
        _ = ((2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-1 / 2 : ℂ)) *
            ((Real.sqrt π : ℂ) * exp (-2 * z)) := by ring
        _ = _ := by rw [hp, one_mul]
  exact hb.trans_isLittleO
    ((isLittleO_cexp_neg_mul_cpow_sectorAtTop (by norm_num : 0 < (2 : ℝ)) hδ s).const_mul_left
      (Real.sqrt π : ℂ))

/-- The full dominant modified-Bessel expansion in every closed right-half-plane sector,
for arbitrary complex order, with the normalization of DLMF 10.40.1. -/
@[dlmf 10.40.E1]
theorem hasAsymptoticExpansion_besselI_sector (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℤ)))
      (fun n => (-1 : ℂ) ^ n * largeArgumentCoefficient ν n)
      (fun z : ℂ => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-z) * besselI ν z) := by
  by_cases hν : -1 / 2 < ν.re
  · exact hasAsymptoticExpansion_besselI_sector_of_neg_half_lt_re hν hδ
  have hneg : -1 / 2 < (-ν).re := by simp only [neg_re]; linarith
  have hI := hasAsymptoticExpansion_besselI_sector_of_neg_half_lt_re hneg hδ
  simp only [largeArgumentCoefficient_neg] at hI
  have hrelation (z : ℂ) : besselI (-ν) z - besselI ν z =
      (2 / (π : ℂ) * sin (ν * π)) * besselK ν z := by
    classical
    by_cases hn : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hn
      rw [besselI_neg_int, sub_self, Complex.sin_int_mul_pi, mul_zero, zero_mul]
    · push Not at hn
      rw [besselK_eq_of_not_int hn, besselE]
      field_simp [sin_mul_pi_ne_zero hn]
  intro N
  have hK := (isLittleO_normalized_besselK_sector ν hδ (-(N : ℂ))).isBigO
  have hK' : (fun z : ℂ => (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) *
      exp (-z) * besselK ν z) =O[sectorAtTop δ] (fun z : ℂ => z ^ (-(N : ℤ))) := by
    simpa only [cpow_neg, cpow_natCast, zpow_neg, zpow_natCast] using hK
  have h := (hI N).sub (hK'.const_mul_left (2 / (π : ℂ) * sin (ν * π)))
  apply h.congr_left
  intro z
  simp only [smul_eq_mul]
  have hr := hrelation z
  linear_combination ((Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 : ℂ) * exp (-z)) * hr

/-- Full lifted-sector `I` expansion, Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem hasAsymptoticExpansion_besselIOnLog (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    HasAsymptoticExpansion (logSector (Real.pi / 2 - δ))
      (fun n w => exp (-(n : ℂ) * w))
      (fun n => (-1 : ℂ) ^ n * largeArgumentCoefficient ν n)
      (fun w => Real.sqrt (2 * Real.pi) * exp (w / 2 - exp w) * besselIOnLog ν w) := by
  have hα : Real.pi / 2 - δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos (Real.pi / 2 - δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h := (hasAsymptoticExpansion_besselI_sector ν hc).comp_tendsto
    (DLMF.Core.tendsto_exp_logSector_sectorAtTop hα)
  have hsc : ∀ n : ℕ, (fun w : ℂ => exp w ^ (-(n : ℤ)))
      =ᶠ[DLMF.Core.logSector (Real.pi / 2 - δ)] (fun w => exp (-(n : ℂ) * w)) := by
    intro n
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [← exp_int_mul]
    simp only [Int.cast_neg, Int.cast_natCast]
  apply (h.congr_scale hsc).congr'
  have he : ∀ᶠ w in DLMF.Core.logSector (Real.pi / 2 - δ),
      |w.im| ≤ Real.pi / 2 - δ := mem_inf_of_right (Set.Subset.rfl)
  filter_upwards [he] with w hw
  have hwl : -Real.pi < w.im := by linarith [(abs_le.mp hw).1, Real.pi_pos]
  have hwu : w.im ≤ Real.pi := by linarith [(abs_le.mp hw).2, Real.pi_pos]
  have hcos : 0 < Real.cos w.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw).1],
      by linarith [(abs_le.mp hw).2]⟩
  have hz : exp w ∈ slitPlane := Or.inl (by rw [exp_re]; positivity)
  have hIb : besselIOnLog ν w = besselI ν (exp w) := by
    have hh := besselIOnLog_log ν hz
    rwa [log_exp hwl hwu] at hh
  have hpow : (2 * exp w) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) * exp (w / 2) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero w)),
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      log_ofReal_mul two_pos (exp_ne_zero w), log_exp hwl hwu]
    norm_num only [ofReal_ofNat]
    have hroot : exp ((Real.log 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      have hr : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
        congr 1
        ring
      simpa only [ofReal_exp, ofReal_div, ofReal_ofNat] using
        congrArg (fun x : ℝ => (x : ℂ)) hr
    calc
      _ = exp ((Real.log 2 : ℂ) / 2) * exp (w / 2) := by
        rw [← exp_add]
        congr 1
        ring
      _ = _ := by rw [hroot]
  have hsqrt : (Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ) =
      (Real.sqrt (2 * π) : ℂ) := by
    norm_cast
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    ring
  simp only [Function.comp_def]
  rw [hpow, hIb]
  calc
    _ = ((Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ)) *
        (exp (w / 2) * exp (-exp w)) * besselI ν (exp w) := by ring
    _ = _ := by rw [hsqrt, ← exp_add, sub_eq_add_neg]

/-- The normalized Macdonald expansion has inverse-power scale on every rotated proper
sector in the principal slit plane. -/
theorem hasAsymptoticExpansion_besselK_normalized_rotSector (ν : ℂ) {δ α : ℝ}
    (hδ : 0 < δ) (hα : |α| < Real.pi / 2) :
    HasAsymptoticExpansion (DLMF.Confluent.rotSectorAtTop δ α)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℤ))) (largeArgumentCoefficient ν)
      (fun z : ℂ => (2 * z) ^ (1 / 2 : ℂ) / (Real.sqrt π : ℂ) * exp z * besselK ν z) := by
  have hs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := (hasAsymptoticExpansion_besselK ν hδ hα).mul_left
    (fun z : ℂ => (2 * z) ^ (1 / 2 : ℂ) / (Real.sqrt π : ℂ))
  have hscaled := h.smul_scale (κ := fun n => 1 / ((Real.sqrt π : ℂ) * (2 : ℂ) ^ n))
    (ψ := fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℤ))) (fun n => ?_)
  · have hcoeff : (fun n => (1 / ((Real.sqrt π : ℂ) * (2 : ℂ) ^ n)) •
        ((Real.sqrt π : ℂ) * DLMF.Confluent.tricomiCoeff (ν + 1 / 2) (2 * ν + 1) n)) =
          largeArgumentCoefficient ν := by
      funext n
      simp only [smul_eq_mul, DLMF.Confluent.tricomiCoeff, largeArgumentCoefficient]
      rw [show ν + 1 / 2 - (2 * ν + 1) + 1 = 1 / 2 - ν by ring]
      field_simp [hs]
    apply (hscaled.congr_coeff hcoeff).congr'
    exact Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring
  · filter_upwards [eventually_mem_slitPlane_rotSectorAtTop hδ hα] with z hz
    have hz0 := slitPlane_ne_zero hz
    have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
    have hp : (2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-((n : ℂ) + 1 / 2)) =
        (2 * z) ^ (-(n : ℤ)) := by
      rw [← cpow_add _ _ hz2, ← cpow_intCast]
      congr 1
      push_cast
      ring
    calc
      _ = ((2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (-((n : ℂ) + 1 / 2))) /
          (Real.sqrt π : ℂ) := by ring
      _ = _ := by
        rw [hp, mul_zpow, zpow_neg, zpow_natCast]
        ring
/-- A principal rotated-sector expansion lifts to any logarithmic filter that remains
strictly inside the principal strip and exponentiates into that rotated sector. -/
theorem hasAsymptoticExpansion_besselKOnLog_of_tendsto_exp (ν : ℂ) {l : Filter ℂ}
    {δ α : ℝ} (hδ : 0 < δ) (hα : |α| < Real.pi / 2)
    (hmap : Tendsto exp l (DLMF.Confluent.rotSectorAtTop δ α))
    (hstrip : ∀ᶠ w in l, w.im ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasAsymptoticExpansion l (fun n w => exp (-(n : ℂ) * w))
      (largeArgumentCoefficient ν)
      (fun w => Real.sqrt (2 / Real.pi) * exp (w / 2 + exp w) * besselKOnLog ν w) := by
  have h := (hasAsymptoticExpansion_besselK_normalized_rotSector ν hδ hα).comp_tendsto hmap
  have hsc : ∀ n : ℕ, (fun w : ℂ => exp w ^ (-(n : ℤ)))
      =ᶠ[l] (fun w => exp (-(n : ℂ) * w)) := by
    intro n
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [← exp_int_mul]
    simp only [Int.cast_neg, Int.cast_natCast]
  apply (h.congr_scale hsc).congr'
  filter_upwards [hstrip] with w hw
  have hz : exp w ∈ slitPlane := expOpenPartialHomeomorph.map_source hw
  have hK : besselK ν (exp w) = besselKOnLog ν w := by
    rw [← besselKOnLog_log ν hz, log_exp hw.1 hw.2.le]
  have hpow : (2 * exp w) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) * exp (w / 2) := by
    simpa only [ofReal_ofNat] using ofReal_mul_exp_cpow_half (by norm_num : 0 ≤ (2 : ℝ))
      ⟨hw.1, hw.2.le⟩
  have hsqrt : (Real.sqrt 2 : ℂ) / (Real.sqrt π : ℂ) = (Real.sqrt (2 / π) : ℂ) := by
    exact_mod_cast (Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ)) π).symm
  simp only [Function.comp_def]
  rw [hpow, hK]
  calc
    _ = ((Real.sqrt 2 : ℂ) / (Real.sqrt π : ℂ)) *
        (exp (w / 2) * exp (exp w)) * besselKOnLog ν w := by ring
    _ = _ := by rw [hsqrt, ← exp_add]

/-- The normalized Macdonald function on a proper right logarithmic sector is negligible
relative to every exponential algebraic scale. -/
theorem isLittleO_normalized_besselKOnLog_right (ν s : ℂ) {α : ℝ}
    (hα : |α| < Real.pi / 2) :
    (fun w : ℂ => Real.sqrt (2 * Real.pi) * exp (w / 2 - exp w) * besselKOnLog ν w)
      =o[DLMF.Core.logSector α] (fun w => exp (w * s)) := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)
  have hmap := DLMF.Core.tendsto_exp_logSector_sectorAtTop
    (by linarith [(abs_lt.mp hα).2, Real.pi_pos] : α ≤ Real.pi)
  have h := (isLittleO_normalized_besselK_sector ν hc s).comp_tendsto hmap
  have he : ∀ᶠ w in DLMF.Core.logSector α, |w.im| ≤ α :=
    mem_inf_of_right Set.Subset.rfl
  have hstrip : ∀ᶠ w in DLMF.Core.logSector α, w.im ∈ Set.Ioo (-Real.pi) Real.pi := by
    filter_upwards [he] with w hw
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, (abs_lt.mp hα).2,
      Real.pi_pos]
  have hfun : (fun w : ℂ => (Real.sqrt π : ℂ) * (2 * exp w) ^ (1 / 2 : ℂ) *
      exp (-exp w) * besselK ν (exp w)) =ᶠ[DLMF.Core.logSector α]
        (fun w : ℂ => Real.sqrt (2 * π) * exp (w / 2 - exp w) * besselKOnLog ν w) := by
    filter_upwards [hstrip] with w hw
    have hz : exp w ∈ slitPlane := expOpenPartialHomeomorph.map_source hw
    have hK : besselK ν (exp w) = besselKOnLog ν w := by
      rw [← besselKOnLog_log ν hz, log_exp hw.1 hw.2.le]
    have hpow : (2 * exp w) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) * exp (w / 2) := by
      simpa only [ofReal_ofNat] using ofReal_mul_exp_cpow_half (by norm_num : 0 ≤ (2 : ℝ))
        ⟨hw.1, hw.2.le⟩
    have hsqrt : (Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt (2 * π) : ℂ) := by
      norm_cast
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      ring
    rw [hpow, hK]
    calc
      _ = ((Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ)) *
          (exp (w / 2) * exp (-exp w)) * besselKOnLog ν w := by ring
      _ = _ := by rw [hsqrt, ← exp_add, sub_eq_add_neg]
  refine h.congr' hfun ?_
  filter_upwards [hstrip] with w hw
  exact exp_cpow_of_im_mem_Ioc ⟨hw.1, hw.2.le⟩ s
/-- A single upper or lower half-turn turns the normalized Macdonald solution into the
normalized dominant modified Bessel solution plus its recessive correction. -/
theorem besselKOnLog_normalized_add_pi_mul_I (ν w : ℂ) (m : ℤ)
    (hm : m = 1 ∨ m = -1) :
    (Real.sqrt (2 / π) : ℂ) * exp ((w + m * π * I) / 2 + exp (w + m * π * I)) *
        besselKOnLog ν (w + m * π * I) =
      (Real.sqrt (2 * π) : ℂ) * exp (w / 2 - exp w) * besselIOnLog ν w +
        ((m : ℂ) * I * exp (-m * π * I * ν) / π) *
          ((Real.sqrt (2 * π) : ℂ) * exp (w / 2 - exp w) * besselKOnLog ν w) := by
  have hE : exp ((m : ℂ) * π * I) = -1 := by
    rcases hm with rfl | rfl <;>
      norm_num [exp_pi_mul_I, exp_neg, neg_mul, mul_neg]
  have hhalf : exp ((m : ℂ) * π * I / 2) = (m : ℂ) * I := by
    rcases hm with rfl | rfl
    · norm_num only [Int.cast_one, one_mul]
      rw [show (π : ℂ) * I / 2 = (π : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
    · norm_num only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [show -((π : ℂ) * I) / 2 = -((π : ℂ) / 2 * I) by ring,
        exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hm2 : (m : ℂ) ^ 2 = 1 := by rcases hm with rfl | rfl <;> norm_num
  have hpoly : (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * ν)) = (m : ℂ) := by
    rcases hm with rfl | rfl <;> norm_num [Polynomial.Chebyshev.U_zero,
      Polynomial.Chebyshev.U_neg_two]
  have hturn := besselKOnLog_add_int_mul_pi ν w m
  rw [hpoly] at hturn
  have hexp : exp (w + m * π * I) = -exp w := by rw [exp_add, hE]; ring
  have hphase : exp ((w + m * π * I) / 2 + exp (w + m * π * I)) =
      (m : ℂ) * I * exp (w / 2 - exp w) := by
    rw [hexp, show (w + (m : ℂ) * π * I) / 2 + -exp w =
      (m : ℂ) * π * I / 2 + (w / 2 - exp w) by ring, exp_add, hhalf]
  have hroot : (Real.sqrt (2 / π) : ℂ) * π = (Real.sqrt (2 * π) : ℂ) := by
    norm_cast
    rw [Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ)),
      Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ = Real.sqrt 2 * (π / Real.sqrt π) := by ring
      _ = _ := by rw [Real.div_sqrt]
  rw [hphase, hturn, ← hroot]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]
  ring_nf
  rw [hm2, I_sq]
  ring
/-- A filter whose upper or lower half-turn lies in a proper right logarithmic sector
has the complete Macdonald expansion on the corresponding continued sheet. -/
theorem hasAsymptoticExpansion_besselKOnLog_of_tendsto_sub_pi_mul_I (ν : ℂ)
    {l : Filter ℂ} {m : ℤ} (hm : m = 1 ∨ m = -1) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 (Real.pi / 2))
    (hmap : Tendsto (fun w : ℂ => w - m * π * I) l (DLMF.Core.logSector β)) :
    HasAsymptoticExpansion l (fun n w => exp (-(n : ℂ) * w))
      (largeArgumentCoefficient ν)
      (fun w => Real.sqrt (2 / Real.pi) * exp (w / 2 + exp w) * besselKOnLog ν w) := by
  let v : ℂ → ℂ := fun w => w - m * π * I
  have hI := hasAsymptoticExpansion_besselIOnLog ν
    (by linarith [hβ.2] : 0 < Real.pi / 2 - β)
    (by linarith [hβ.1] : Real.pi / 2 - β < Real.pi / 2)
  rw [show Real.pi / 2 - (Real.pi / 2 - β) = β by ring] at hI
  have hE : exp ((m : ℂ) * π * I) = -1 := by
    rcases hm with rfl | rfl <;> norm_num [exp_pi_mul_I, exp_neg, neg_mul, mul_neg]
  have hphase (n : ℕ) (w : ℂ) : exp (-(n : ℂ) * v w) =
      (-1 : ℂ) ^ n * exp (-(n : ℂ) * w) := by
    dsimp only [v]
    calc
      _ = exp ((n : ℂ) * ((m : ℂ) * π * I)) * exp (-(n : ℂ) * w) := by
        rw [← exp_add]
        congr 1
        ring
      _ = _ := by rw [exp_nat_mul, hE]
  have hshift := (hI.comp_tendsto hmap).smul_scale (κ := fun n => (-1 : ℂ) ^ n)
    (ψ := fun (n : ℕ) (w : ℂ) => exp (-(n : ℂ) * w))
    (fun n => Eventually.of_forall fun w => hphase n w)
  have hcoeff : (fun n => (-1 : ℂ) ^ n •
      ((-1 : ℂ) ^ n * largeArgumentCoefficient ν n)) = largeArgumentCoefficient ν := by
    funext n
    simp only [smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hshift' := hshift.congr_coeff hcoeff
  have hα : |β| < Real.pi / 2 := by simpa only [abs_of_pos hβ.1] using hβ.2
  intro N
  have hsmall := (isLittleO_normalized_besselKOnLog_right ν (-(N : ℂ)) hα).comp_tendsto hmap
  have hscale : (fun w : ℂ => exp (v w * -(N : ℂ))) =O[l]
      (fun w : ℂ => exp (-(N : ℂ) * w)) := by
    apply (isBigO_const_mul_self ((-1 : ℂ) ^ N)
      (fun w : ℂ => exp (-(N : ℂ) * w)) l).congr_left
    intro w
    calc
      _ = exp (-(N : ℂ) * v w) := (hphase N w).symm
      _ = _ := by congr 1; ring
  have hbound := hsmall.isBigO.trans hscale
  let c : ℂ := (m : ℂ) * I * exp (-m * π * I * ν) / π
  have h := (hshift' N).add (hbound.const_mul_left c)
  apply h.congr_left
  intro w
  have hp := besselKOnLog_normalized_add_pi_mul_I ν (v w) m hm
  rw [show v w + (m : ℂ) * π * I = w by dsimp only [v]; ring] at hp
  dsimp only [Function.comp_def, Pi.add_apply, c]
  rw [hp]
  ring

/-- Full lifted-sector `K` expansion, Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem hasAsymptoticExpansion_besselKOnLog (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * Real.pi / 2) :
    HasAsymptoticExpansion (logSector (3 * Real.pi / 2 - δ))
      (fun n w => exp (-(n : ℂ) * w)) (largeArgumentCoefficient ν)
      (fun w => Real.sqrt (2 / Real.pi) * exp (w / 2 + exp w) * besselKOnLog ν w) := by
  let ε : ℝ := min δ (min (Real.pi / 4) (3 * Real.pi / 2 - δ))
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith [Real.pi_pos]) (by linarith [hδπ]))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεπ : ε ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_left _ _)
  let α : ℝ := Real.pi / 2 - ε / 2
  let β : ℝ := Real.pi / 2 - ε
  have hαpos : 0 < α := by dsimp only [α]; linarith [hεπ, Real.pi_pos]
  have hαhalf : α < Real.pi / 2 := by dsimp only [α]; linarith [hε]
  have hαabs : |α| < Real.pi / 2 := by rw [abs_of_pos hαpos]; exact hαhalf
  have hβ : β ∈ Set.Ioo 0 (Real.pi / 2) := by
    constructor <;> dsimp only [β] <;> linarith [hε, hεπ, Real.pi_pos]
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hαabs)
  have hαπ : α ≤ Real.pi := by linarith [Real.pi_pos]
  let L : Filter ℂ := DLMF.Core.logSector (3 * Real.pi / 2 - δ)
  let Apos : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ Real.pi - ε}
  let Aneg : Set ℂ := {w | -Real.pi + ε ≤ w.im ∧ w.im ≤ 0}
  let B : Set ℂ := {w | Real.pi - ε ≤ w.im}
  let C : Set ℂ := {w | w.im ≤ -Real.pi + ε}
  have hRe : Tendsto (fun w : ℂ => Real.exp w.re) L atTop :=
    tendsto_comap.mono_left inf_le_left
  have hReS (S : Set ℂ) :
      Tendsto (fun w : ℂ => Real.exp w.re) (L ⊓ 𝓟 S) atTop := hRe.mono_left inf_le_left
  have hpos : ∀ᶠ w : ℂ in L ⊓ 𝓟 Apos, 0 ≤ w.im ∧ w.im ≤ Real.pi - ε :=
    mem_inf_of_right Set.Subset.rfl
  have hneg : ∀ᶠ w : ℂ in L ⊓ 𝓟 Aneg, -Real.pi + ε ≤ w.im ∧ w.im ≤ 0 :=
    mem_inf_of_right Set.Subset.rfl
  have hupper : ∀ᶠ w : ℂ in L ⊓ 𝓟 B, Real.pi - ε ≤ w.im :=
    mem_inf_of_right Set.Subset.rfl
  have hlower : ∀ᶠ w : ℂ in L ⊓ 𝓟 C, w.im ≤ -Real.pi + ε :=
    mem_inf_of_right Set.Subset.rfl
  have hwidth : ∀ᶠ w : ℂ in L, |w.im| ≤ 3 * Real.pi / 2 - δ :=
    mem_inf_of_right Set.Subset.rfl
  have hshiftpos : Tendsto (fun w : ℂ => w - (α : ℂ) * I)
      (L ⊓ 𝓟 Apos) (DLMF.Core.logSector α) := by
    apply DLMF.Core.tendsto_logSector_iff.mpr
    constructor
    · simpa only [sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero] using hReS Apos
    · filter_upwards [hpos] with w hw
      simp only [sub_im, mul_I_im, ofReal_re]
      apply abs_le.mpr
      constructor <;> dsimp only [α] <;> linarith [hw.1, hw.2]
  have hshiftneg : Tendsto (fun w : ℂ => w + (α : ℂ) * I)
      (L ⊓ 𝓟 Aneg) (DLMF.Core.logSector α) := by
    apply DLMF.Core.tendsto_logSector_iff.mpr
    constructor
    · simpa only [add_re, mul_I_re, ofReal_im, neg_zero, add_zero] using hReS Aneg
    · filter_upwards [hneg] with w hw
      simp only [add_im, mul_I_im, ofReal_re]
      apply abs_le.mpr
      constructor <;> dsimp only [α] <;> linarith [hw.1, hw.2]
  have hmapPos : Tendsto exp (L ⊓ 𝓟 Apos) (DLMF.Confluent.rotSectorAtTop (Real.cos α) (-α)) := by
    rw [DLMF.Confluent.rotSectorAtTop, tendsto_comap_iff]
    apply ((DLMF.Core.tendsto_exp_logSector_sectorAtTop hαπ).comp hshiftpos).congr
    intro w
    dsimp only [Function.comp_def]
    rw [show w - (α : ℂ) * I = w + ((-α : ℝ) : ℂ) * I by push_cast; ring, exp_add]
  have hmapNeg : Tendsto exp (L ⊓ 𝓟 Aneg) (DLMF.Confluent.rotSectorAtTop (Real.cos α) α) := by
    rw [DLMF.Confluent.rotSectorAtTop, tendsto_comap_iff]
    apply ((DLMF.Core.tendsto_exp_logSector_sectorAtTop hαπ).comp hshiftneg).congr
    intro w
    dsimp only [Function.comp_def]
    rw [exp_add]
  have hcentralPos := hasAsymptoticExpansion_besselKOnLog_of_tendsto_exp ν hc
    (by simpa only [abs_neg] using hαabs) hmapPos (hpos.mono fun w hw =>
      ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2]⟩)
  have hcentralNeg := hasAsymptoticExpansion_besselKOnLog_of_tendsto_exp ν hc hαabs
    hmapNeg (hneg.mono fun w hw =>
      ⟨by linarith [hw.1], by linarith [hw.2, Real.pi_pos]⟩)
  have hmapUpper : Tendsto (fun w : ℂ => w - (π : ℂ) * I)
      (L ⊓ 𝓟 B) (DLMF.Core.logSector β) := by
    apply DLMF.Core.tendsto_logSector_iff.mpr
    constructor
    · simpa only [sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero] using hReS B
    · filter_upwards [hupper, hwidth.filter_mono inf_le_left] with w hw hW
      simp only [sub_im, mul_I_im, ofReal_re]
      apply abs_le.mpr
      constructor <;> dsimp only [β] <;>
        linarith [(abs_le.mp hW).1, (abs_le.mp hW).2, hεδ, hεπ]
  have hmapLower : Tendsto (fun w : ℂ => w + (π : ℂ) * I)
      (L ⊓ 𝓟 C) (DLMF.Core.logSector β) := by
    apply DLMF.Core.tendsto_logSector_iff.mpr
    constructor
    · simpa only [add_re, mul_I_re, ofReal_im, neg_zero, add_zero] using hReS C
    · filter_upwards [hlower, hwidth.filter_mono inf_le_left] with w hw hW
      simp only [add_im, mul_I_im, ofReal_re]
      apply abs_le.mpr
      constructor <;> dsimp only [β] <;>
        linarith [(abs_le.mp hW).1, (abs_le.mp hW).2, hεδ, hεπ]
  have houterUpper := hasAsymptoticExpansion_besselKOnLog_of_tendsto_sub_pi_mul_I ν
    (m := 1) (Or.inl rfl) hβ (by simpa only [Int.cast_one, one_mul] using hmapUpper)
  have houterLower := hasAsymptoticExpansion_besselKOnLog_of_tendsto_sub_pi_mul_I ν
    (m := -1) (Or.inr rfl) hβ (by
      simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] using hmapLower)
  have hunion : Apos ∪ Aneg ∪ B ∪ C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    by_cases hw : 0 ≤ w.im
    · by_cases hb : w.im ≤ Real.pi - ε
      · exact Or.inl (Or.inl (Or.inl ⟨hw, hb⟩))
      · exact Or.inl (Or.inr (lt_of_not_ge hb).le)
    · by_cases hc : -Real.pi + ε ≤ w.im
      · exact Or.inl (Or.inl (Or.inr ⟨hc, (lt_of_not_ge hw).le⟩))
      · exact Or.inr (lt_of_not_ge hc).le
  have hcover : (L ⊓ 𝓟 Apos) ⊔ (L ⊓ 𝓟 Aneg) ⊔ (L ⊓ 𝓟 B) ⊔ (L ⊓ 𝓟 C) = L := by
    rw [← inf_sup_left, ← inf_sup_left, ← inf_sup_left,
      sup_principal, sup_principal, sup_principal, hunion, principal_univ,
      inf_top_eq]
  intro N
  have h := (((hcentralPos N).sup (hcentralNeg N)).sup (houterUpper N)).sup (houterLower N)
  rw [hcover] at h
  exact h

/-- Both lifted Hankel expansions follow from the quarter-turn Macdonald connection,
with their exact exponential normalizations and the full continued sectors. -/
theorem hasAsymptoticExpansion_hankelOnLog (ν : ℂ) (first : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * Real.pi / 2) :
    let sign : ℂ := if first then 1 else -1
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w - sign * I * π / 2)
        (DLMF.Core.logSector (3 * Real.pi / 2 - δ)))
      (fun n w => exp (-(n : ℂ) * w))
      (fun n => (sign * I) ^ n * largeArgumentCoefficient ν n)
      (fun w => Real.sqrt (π / 2) *
        exp (w / 2 - sign * I * (exp w - ν * π / 2 - π / 4)) *
          (if first then hankelH1OnLog ν w else hankelH2OnLog ν w)) := by
  let sign : ℂ := if first then 1 else -1
  let v : ℂ → ℂ := fun w => w - sign * I * π / 2
  let l : Filter ℂ := comap v (DLMF.Core.logSector (3 * Real.pi / 2 - δ))
  have hs : sign = 1 ∨ sign = -1 := by cases first <;> simp [sign]
  have hs2 : sign ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hE : exp (sign * I * π / 2) = sign * I := by
    rcases hs with h | h <;> rw [h]
    · norm_num only [one_mul]
      rw [show I * (π : ℂ) / 2 = (π : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
    · norm_num only [neg_mul, one_mul]
      rw [show -(I * (π : ℂ)) / 2 = -((π : ℂ) / 2 * I) by ring,
        exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hExp (w : ℂ) : exp (v w) = -sign * I * exp w := by
    have hi : exp (-(sign * I * π / 2)) = -sign * I := by
      rcases hs with h | h <;> rw [h]
      · norm_num only [one_mul]
        rw [show -(I * (π : ℂ) / 2) = -((π : ℂ) / 2 * I) by ring,
          exp_neg, exp_pi_div_two_mul_I, inv_I]
        simp only [neg_one_mul]
      · norm_num only [neg_mul, one_mul]
        rw [show -(-(I * (π : ℂ)) / 2) = (π : ℂ) / 2 * I by ring,
          exp_pi_div_two_mul_I]
    dsimp only [v]
    rw [sub_eq_add_neg, exp_add, hi]
    ring
  have hconn (w : ℂ) : (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) =
      2 * sign / ((π : ℂ) * I) * exp (-sign * I * π * ν / 2) * besselKOnLog ν (v w) := by
    cases first
    · simpa only [sign, v, Bool.false_eq_true, ↓reduceIte, mul_neg_one, neg_mul, one_mul, neg_neg,
        neg_div, sub_neg_eq_add] using hankelH2OnLog_eq_besselKOnLog ν w
    · simpa only [sign, v, ↓reduceIte, mul_one, one_mul, neg_mul] using
        hankelH1OnLog_eq_besselKOnLog ν w
  have hroot : (Real.sqrt (π / 2) : ℂ) * 2 = (Real.sqrt (2 / π) : ℂ) * π := by
    norm_cast
    have hE₁ : Real.sqrt (π / 2) * 2 = Real.sqrt (2 * π) := by
      calc
        _ = Real.sqrt (π / 2) * Real.sqrt 4 := by norm_num
        _ = Real.sqrt ((π / 2) * 4) :=
          (Real.sqrt_mul (by positivity : 0 ≤ π / 2) 4).symm
        _ = _ := by congr 1; ring
    have hE₂ : Real.sqrt (2 / π) * π = Real.sqrt (2 * π) := by
      rw [Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ)),
        Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      calc
        _ = Real.sqrt 2 * (π / Real.sqrt π) := by ring
        _ = _ := by rw [Real.div_sqrt]
    exact hE₁.trans hE₂.symm
  have hnorm (w : ℂ) :
      (Real.sqrt (π / 2) : ℂ) * exp (w / 2 - sign * I *
        (exp w - ν * π / 2 - π / 4)) *
          (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) =
      (Real.sqrt (2 / π) : ℂ) * exp (v w / 2 + exp (v w)) * besselKOnLog ν (v w) := by
    have he : exp (w / 2 - sign * I * (exp w - ν * π / 2 - π / 4)) *
        exp (-sign * I * π * ν / 2) = exp (v w / 2 + exp (v w)) * (sign * I) := by
      rw [← exp_add]
      have heq : (w / 2 - sign * I * (exp w - ν * π / 2 - π / 4)) +
          (-sign * I * π * ν / 2) = (v w / 2 + exp (v w)) + sign * I * π / 2 := by
        rw [hExp]
        dsimp only [v]
        ring
      rw [heq, exp_add, hE]
    rw [hconn]
    calc
      _ = ((Real.sqrt (π / 2) : ℂ) * 2 * sign / ((π : ℂ) * I)) *
          (exp (w / 2 - sign * I * (exp w - ν * π / 2 - π / 4)) *
            exp (-sign * I * π * ν / 2)) * besselKOnLog ν (v w) := by ring
      _ = ((Real.sqrt (π / 2) : ℂ) * 2 * sign / ((π : ℂ) * I)) *
          (exp (v w / 2 + exp (v w)) * (sign * I)) * besselKOnLog ν (v w) := by rw [he]
      _ = ((Real.sqrt (π / 2) : ℂ) * 2 / π) *
          exp (v w / 2 + exp (v w)) * besselKOnLog ν (v w) := by
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hπ]
        ring_nf
        simp only [hs2, one_mul]
      _ = _ := by rw [(div_eq_iff (ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr hroot]
  have hK := (hasAsymptoticExpansion_besselKOnLog ν hδ hδπ).comp_tendsto
    (tendsto_comap : Tendsto v l (DLMF.Core.logSector (3 * Real.pi / 2 - δ)))
  have hphase (n : ℕ) (w : ℂ) : exp (-(n : ℂ) * v w) =
      (sign * I) ^ n * exp (-(n : ℂ) * w) := by
    dsimp only [v]
    calc
      _ = exp ((n : ℂ) * (sign * I * π / 2)) * exp (-(n : ℂ) * w) := by
        rw [← exp_add]
        congr 1
        ring
      _ = _ := by rw [exp_nat_mul, hE]
  have hscaled := hK.smul_scale (κ := fun n => (sign * I) ^ n)
    (ψ := fun (n : ℕ) (w : ℂ) => exp (-(n : ℂ) * w))
    (fun n => Eventually.of_forall fun w => hphase n w)
  have hfinal := hscaled.congr' (Eventually.of_forall fun w => (hnorm w).symm)
  simpa only [sign, v, l, smul_eq_mul] using hfinal

/-- First Hankel expansion on `-π+δ ≤ Im w ≤ 2π-δ`,
Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem hasAsymptoticExpansion_hankelH1OnLog (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * Real.pi / 2) :
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w - I * Real.pi / 2) (logSector (3 * Real.pi / 2 - δ)))
      (fun n w => exp (-(n : ℂ) * w))
      (fun n => I ^ n * largeArgumentCoefficient ν n)
      (fun w => Real.sqrt (Real.pi / 2) *
        exp (w / 2 - I * (exp w - ν * Real.pi / 2 - Real.pi / 4)) *
        hankelH1OnLog ν w) := by
  simpa using hasAsymptoticExpansion_hankelOnLog ν true hδ hδπ

/-- Second Hankel expansion on `-2π+δ ≤ Im w ≤ π-δ`,
Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem hasAsymptoticExpansion_hankelH2OnLog (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * Real.pi / 2) :
    HasAsymptoticExpansion
      (comap (fun w : ℂ => w + I * Real.pi / 2) (logSector (3 * Real.pi / 2 - δ)))
      (fun n w => exp (-(n : ℂ) * w))
      (fun n => (-I) ^ n * largeArgumentCoefficient ν n)
      (fun w => Real.sqrt (Real.pi / 2) *
        exp (w / 2 + I * (exp w - ν * Real.pi / 2 - Real.pi / 4)) *
        hankelH2OnLog ν w) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, mul_neg_one, neg_mul, one_mul,
    neg_div, sub_neg_eq_add, neg_neg] using
    hasAsymptoticExpansion_hankelOnLog ν false hδ hδπ


/-- Both Hankel remainders retain their exact complex exponential size on the full
continued logarithmic sectors. -/
theorem isBigO_hankelOnLog_remainder (ν : ℂ) (first : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * π / 2) (N : ℕ) :
    let sign : ℂ := if first then 1 else -1
    (fun w : ℂ => (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) -
      hankelOnLogPartialSum ν first N w)
      =O[comap (fun w : ℂ => w - sign * I * π / 2) (logSector (3 * π / 2 - δ))]
        (fun w : ℂ => exp ((-(N : ℂ) - 1 / 2) * w +
          sign * I * (exp w - ν * π / 2 - π / 4))) := by
  let sign : ℂ := if first then 1 else -1
  let χ : ℂ → ℂ := fun w => exp w - ν * π / 2 - π / 4
  let g : ℂ → ℂ := fun w => (Real.sqrt (2 / π) : ℂ) * exp (-w / 2 + sign * I * χ w)
  have hroot : (Real.sqrt (2 / π) : ℂ) * (Real.sqrt (π / 2) : ℂ) = 1 := by
    norm_cast
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / π)]
    have hp : (2 : ℝ) / π * (π / 2) = 1 := by field_simp
    rw [hp, Real.sqrt_one]
  have hinv (w : ℂ) : g w * ((Real.sqrt (π / 2) : ℂ) *
      exp (w / 2 - sign * I * χ w) *
        (if first then hankelH1OnLog ν w else hankelH2OnLog ν w)) =
      (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) := by
    dsimp only [g]
    calc
      _ = ((Real.sqrt (2 / π) : ℂ) * (Real.sqrt (π / 2) : ℂ)) *
          (exp (-w / 2 + sign * I * χ w) * exp (w / 2 - sign * I * χ w)) *
            (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) := by ring
      _ = _ := by
        rw [hroot, ← exp_add, show (-w / 2 + sign * I * χ w) +
          (w / 2 - sign * I * χ w) = 0 by ring, exp_zero]
        simp only [one_mul]
  have h := ((hasAsymptoticExpansion_hankelOnLog ν first hδ hδπ).mul_left g) N
  simp only [smul_eq_mul] at h
  have hleft (w : ℂ) : g w * ((Real.sqrt (π / 2) : ℂ) *
      exp (w / 2 - sign * I * χ w) *
        (if first then hankelH1OnLog ν w else hankelH2OnLog ν w)) -
      ∑ n ∈ Finset.range N,
        (g w * exp (-(n : ℂ) * w)) * ((sign * I) ^ n * largeArgumentCoefficient ν n) =
      (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) -
        g w * ∑ n ∈ Finset.range N,
          (sign * I) ^ n * largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) := by
    rw [hinv, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by ring
  have hright (w : ℂ) : g w * exp (-(N : ℂ) * w) = (Real.sqrt (2 / π) : ℂ) *
      exp ((-(N : ℂ) - 1 / 2) * w + sign * I * χ w) := by
    dsimp only [g]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  exact ((h.congr_left hleft).congr_right hright).of_const_mul_right


/-- The Hankel remainders admit the shared absolute exponential envelope on every
proper principal logarithmic sector. -/
theorem isBigO_hankelOnLog_remainder_logSector (ν : ℂ) (first : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < π) (N : ℕ) :
    (fun w : ℂ => (if first then hankelH1OnLog ν w else hankelH2OnLog ν w) -
      hankelOnLogPartialSum ν first N w)
      =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
  let sign : ℂ := if first then 1 else -1
  have hs : sign = 1 ∨ sign = -1 := by cases first <;> simp [sign]
  have hre (w : ℂ) : (w - sign * I * π / 2).re = w.re := by
    rcases hs with h | h <;> rw [h] <;> simp
  have him (w : ℂ) : |(w - sign * I * π / 2).im| ≤ |w.im| + π / 2 := by
    rcases hs with h | h <;> rw [h]
    · simpa [sub_eq_add_neg, neg_div, abs_of_nonneg (by positivity : 0 ≤ π / 2)] using
        abs_add_le w.im (-(π / 2))
    · simpa [sub_eq_add_neg, neg_div, abs_of_nonneg (by positivity : 0 ≤ π / 2)] using
        abs_add_le w.im (π / 2)
  have hbase := tendsto_logSector_iff.mp (tendsto_id :
    Tendsto (fun w : ℂ => w) (logSector (π - δ)) (logSector (π - δ)))
  simp only [id_eq] at hbase
  have hshift : Tendsto (fun w : ℂ => w - sign * I * π / 2)
      (logSector (π - δ)) (logSector (3 * π / 2 - δ)) := by
    apply tendsto_logSector_iff.mpr
    constructor
    · simpa only [hre] using hbase.1
    · filter_upwards [hbase.2] with w hw
      exact (him w).trans (by linarith)
  have h := (isBigO_hankelOnLog_remainder ν first hδ
    (by linarith [Real.pi_pos]) N).mono hshift.le_comap
  have henv : (fun w : ℂ => exp ((-(N : ℂ) - 1 / 2) * w +
      sign * I * (exp w - ν * π / 2 - π / 4))) =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
    apply IsBigO.of_bound (Real.exp (|ν.im| * π / 2))
    filter_upwards [] with w
    rw [norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rcases hs with hs | hs <;> rw [hs] <;>
      norm_num [mul_re, mul_im]
    · nlinarith [le_abs_self ν.im, neg_le_abs (exp w).im, Real.pi_pos]
    · nlinarith [neg_le_abs ν.im, le_abs_self (exp w).im, Real.pi_pos]
  exact h.trans henv

/-- The two Hankel partial sums split into the ordinary cosine and sine sums. -/
theorem hankelOnLogPartialSum_eq_cos_add_sin (ν : ℂ) (first : Bool) (N : ℕ) (w : ℂ) :
    let sign : ℂ := if first then 1 else -1
    hankelOnLogPartialSum ν first N w = (Real.sqrt (2 / π) : ℂ) * exp (-w / 2) *
      ((∑ n ∈ Finset.range N, largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) *
          cos (exp w - ν * π / 2 - π / 4 + n * π / 2)) +
        sign * I * ∑ n ∈ Finset.range N,
          largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) *
            sin (exp w - ν * π / 2 - π / 4 + n * π / 2)) := by
  let sign : ℂ := if first then 1 else -1
  let χ : ℂ := exp w - ν * π / 2 - π / 4
  have hs : sign = 1 ∨ sign = -1 := by cases first <;> simp [sign]
  have hE : exp (sign * I * π / 2) = sign * I := by
    rcases hs with h | h <;> rw [h]
    · norm_num only [one_mul]
      rw [show I * (π : ℂ) / 2 = (π : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
    · norm_num only [neg_mul, one_mul]
      rw [show -(I * (π : ℂ)) / 2 = -((π : ℂ) / 2 * I) by ring,
        exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hterm (n : ℕ) : exp (sign * I * χ) * (sign * I) ^ n =
      cos (χ + n * π / 2) + sign * I * sin (χ + n * π / 2) := by
    calc
      _ = exp (sign * I * χ) * exp ((n : ℂ) * (sign * I * π / 2)) := by
        rw [exp_nat_mul, hE]
      _ = exp ((sign * (χ + n * π / 2)) * I) := by
        rw [← exp_add]
        congr 1
        ring
      _ = _ := by
        rw [exp_mul_I]
        rcases hs with hs | hs <;> rw [hs] <;>
          simp only [one_mul, neg_one_mul, cos_neg, sin_neg] <;> ring
  calc
    _ = (Real.sqrt (2 / π) : ℂ) * exp (-w / 2) *
        (exp (sign * I * χ) * ∑ n ∈ Finset.range N,
          (sign * I) ^ n * largeArgumentCoefficient ν n * exp (-(n : ℂ) * w)) := by
      dsimp only [hankelOnLogPartialSum, sign, χ]
      rw [exp_add]
      ring
    _ = (Real.sqrt (2 / π) : ℂ) * exp (-w / 2) *
        ∑ n ∈ Finset.range N, largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) *
          (cos (χ + n * π / 2) + sign * I * sin (χ + n * π / 2)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      calc
        _ = (largeArgumentCoefficient ν n * exp (-(n : ℂ) * w)) *
            (exp (sign * I * χ) * (sign * I) ^ n) := by ring
        _ = _ := by rw [hterm]

    _ = _ := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [χ]
      ring

/-- The ordinary first-kind expansion with the full complex-sector error scale,
Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem isBigO_besselJOnLog_remainder (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun w : ℂ => besselJOnLog ν w - Real.sqrt (2 / Real.pi) * exp (-w / 2) *
      ∑ n ∈ Finset.range N, largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) *
        cos (exp w - ν * Real.pi / 2 - Real.pi / 4 + n * Real.pi / 2))
      =O[logSector (Real.pi - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
  have h₁ := isBigO_hankelOnLog_remainder_logSector ν true hδ hδπ N
  have h₂ := isBigO_hankelOnLog_remainder_logSector ν false hδ hδπ N
  have h₁' : (fun w : ℂ => hankelH1OnLog ν w - hankelOnLogPartialSum ν true N w)
      =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
    simpa only [hankelOnLogPartialSum, ↓reduceIte] using h₁
  have h₂' : (fun w : ℂ => hankelH2OnLog ν w - hankelOnLogPartialSum ν false N w)
      =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
    simpa only [hankelOnLogPartialSum, Bool.false_eq_true, ↓reduceIte] using h₂
  refine ((h₁'.add h₂').const_mul_left (1 / 2 : ℂ)).congr_left fun w => ?_
  rw [hankelOnLogPartialSum_eq_cos_add_sin ν true,
    hankelOnLogPartialSum_eq_cos_add_sin ν false]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    hankelH1OnLog, hankelH2OnLog]
  ring

/-- The ordinary second-kind expansion with the full complex-sector error scale,
Temme (9.49)–(9.55), synopsis TEM-09-09. -/
theorem isBigO_besselYOnLog_remainder (ν : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun w : ℂ => besselYOnLog ν w - Real.sqrt (2 / Real.pi) * exp (-w / 2) *
      ∑ n ∈ Finset.range N, largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) *
        sin (exp w - ν * Real.pi / 2 - Real.pi / 4 + n * Real.pi / 2))
      =O[logSector (Real.pi - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
  have h₁ := isBigO_hankelOnLog_remainder_logSector ν true hδ hδπ N
  have h₂ := isBigO_hankelOnLog_remainder_logSector ν false hδ hδπ N
  have h₁' : (fun w : ℂ => hankelH1OnLog ν w - hankelOnLogPartialSum ν true N w)
      =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
    simpa only [hankelOnLogPartialSum, ↓reduceIte] using h₁
  have h₂' : (fun w : ℂ => hankelH2OnLog ν w - hankelOnLogPartialSum ν false N w)
      =O[logSector (π - δ)]
        (fun w : ℂ => Real.exp (|(exp w).im| - ((N : ℝ) + 1 / 2) * w.re)) := by
    simpa only [hankelOnLogPartialSum, Bool.false_eq_true, ↓reduceIte] using h₂
  refine ((h₁'.sub h₂').const_mul_left (-I / 2)).congr_left fun w => ?_
  rw [hankelOnLogPartialSum_eq_cos_add_sin ν true,
    hankelOnLogPartialSum_eq_cos_add_sin ν false]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    hankelH1OnLog, hankelH2OnLog]
  generalize (∑ n ∈ Finset.range N, largeArgumentCoefficient ν n *
    exp (-(n : ℂ) * w) * cos (exp w - ν * π / 2 - π / 4 + n * π / 2)) = C
  generalize (∑ n ∈ Finset.range N, largeArgumentCoefficient ν n *
    exp (-(n : ℂ) * w) * sin (exp w - ν * π / 2 - π / 4 + n * π / 2)) = S
  ring_nf
  rw [I_sq]
  ring


end DLMF.Bessel
