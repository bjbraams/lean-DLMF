/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.UnitArgumentDougallLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.GeneralizedHypergeometric.Watson
import DLMF.GeneralizedHypergeometric.Whipple
import DLMF.GeneralizedHypergeometric.Thomae
import DLMF.Hypergeometric.FiniteConvolution
import DLMF.GeneralizedHypergeometric.WhippleTerminating
import DLMF.GeneralizedHypergeometric.UnitParameterAnalyticity
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.Hypergeometric.Identities.Whipple
import DLMF.Hypergeometric.Identities.Dixon
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.GeneralizedHypergeometric.TerminatingUnitArgument
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Hypergeometric.Saalschutz

/-!
# `ₚF_q` at unit argument (DLMF §16.4)

Whipple's and Dougall's sums, the transformations and recurrences of `₃F₂(1)` and `₄F₃(1)`, and
Dougall's bilateral sum. The finite ratio sums and the Dixon and Watson sums (DLMF 16.4.2_5,
16.4.5, 16.4.6) live in `DLMF.GeneralizedHypergeometric.TerminatingUnitArgument`.

## Main definitions

* `gen3F2UnitThomae`: the Thomae expression continuing `₃F₂(1)` in its parameters.

## Main results

* `generalizedHypergeometric_whipple_3F2_sum`, `generalizedHypergeometric_whipple_3F2_terminating`:
  Whipple's sum, DLMF 16.4.7–16.4.8.
* `generalizedHypergeometric_dougall_5F4_sum`: Dougall's `₅F₄(1)` sum, DLMF 16.4.9; the finite
  forms are in `DLMF.GeneralizedHypergeometric.UnitArgumentDougall`.
* `generalizedHypergeometric_3F2_unit_transformation`, `analyticOnNhd_gen3F2UnitThomae_params`: DLMF
  16.4.11.
* `generalizedHypergeometric_3F2_unit_recurrence`,
  `generalizedHypergeometric_3F2_unit_recurrence_two`: DLMF 16.4.12–16.4.13.
* `generalizedHypergeometric_balanced_4F3_transformation`: DLMF 16.4.14.
* `generalizedHypergeometric_whipple_general`,
  `generalizedHypergeometric_whipple_nonterminating_left`: Whipple's transformation, DLMF 16.4.15.
* `generalizedHypergeometric_dougall_bilateral`: Dougall's bilateral sum, DLMF 16.4.17.

## Implementation notes

The predicates `IsWellPoised`, `IsVeryWellPoised` and `IsKBalanced` (DLMF 16.4.1–16.4.2) are in
`DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries`. Finite parity and finite Dougall
identities use Pochhammer quotients, which retain the removable cases hidden by quotients of poles
in the printed Gamma formulas. Lower parameters retain the chapter's nonpositive-integer exclusions,
except the explicitly cancelled finite pair in 16.4.2_5. Convergence at unity is always stated
before a nonterminating sum is used. The bilateral evaluation uses `dougall_bilateral` and Mathlib's
`Complex.Gamma_mul_Gamma_one_sub`, preserving integral lower parameters. The balanced `₄F₃`
transformation 16.4.14 is the convolution form `balanced_4F3_convolution_of_regular` of Whipple's
transformation.
-/

public section
open Complex Filter Set Finset
open scoped Topology Real
noncomputable section
namespace DLMF.Hypergeometric

/-- Whipple 3F2 sum, including every terminating integer a. -/
@[dlmf 16.4.E7]
theorem generalizedHypergeometric_whipple_3F2_sum (a c d : ℂ)
    (hb : LowerParametersRegular {d, 2 * c - d + 1})
    (h : 0 < c.re ∨ ∃ n : ℤ, a = n) :
    generalizedHypergeometric {a, 1 - a, c} {d, 2 * c - d + 1} 1 =
      Real.pi * Gamma d * Gamma (2 * c - d + 1) * (2 : ℂ) ^ (1 - 2 * c) /
      (Gamma (c + (a - d + 1) / 2) * Gamma (c + 1 - (a + d) / 2) *
        Gamma ((a + d) / 2) * Gamma ((d - a + 1) / 2)) := by
  exact WhippleSummation.generalizedHypergeometric_eq hb h

/-- Whipple terminating 3F2 sum in finite products. -/
@[dlmf 16.4.E8]
theorem generalizedHypergeometric_whipple_3F2_terminating (n : ℕ) (a d : ℂ)
    (hb : LowerParametersRegular {d, 1 - d - 2 * n}) :
    generalizedHypergeometricTruncated n {(-n : ℂ), a, 1 - a} {d, 1 - d - 2 * n} 1 =
      pochhammer ((a + d) / 2) n * pochhammer ((d - a + 1) / 2) n /
        (pochhammer (d / 2) n * pochhammer ((d + 1) / 2) n) :=
  generalizedHypergeometricTruncated_whipple_sum n a d hb

/-- The two convergent 3F2 unity sums in the common region. -/
@[dlmf 16.4.E11]
theorem generalizedHypergeometric_3F2_unit_transformation (a b c d e : ℂ)
    (hb : LowerParametersRegular {d, e, d + e - b - c})
    (hconv : 0 < (d + e - a - b - c).re) (hea : 0 < (e - a).re) :
    generalizedHypergeometric {a, b, c} {d, e} 1 = Gamma e * Gamma (d + e - a - b - c) /
      (Gamma (e - a) * Gamma (d + e - b - c)) *
      generalizedHypergeometric {a, d - b, d - c} {d, d + e - b - c} 1 := by
  exact ThomaeTransformation.generalizedHypergeometric_eq hb hconv hea

/-- A balanced three-over-two unit series sums to the declared value throughout its
absolute-convergence region, including every terminating upper-parameter case. -/
private lemma hasSum_gen3F2_one {a b c d e : ℂ} (hb : LowerParametersRegular {d, e})
    (hconv : 0 < (d + e - a - b - c).re ∨ IsTerminating {a, b, c}) :
    HasSum (generalizedHypergeometricCoeff {a, b, c} {d, e})
        (generalizedHypergeometric {a, b, c} {d, e} 1) := by
  rcases hconv with hconv | ha
  · apply generalizedHypergeometric_one_hasSum (by simp) hb
    have hE : parameterExcess {a, b, c} {d, e} = d + e - a - b - c := by
      simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
          Multiset.sum_singleton]
      ring
    rw [hE]
    exact hconv
  · exact generalizedHypergeometric_one_hasSum_of_summable hb
        (generalizedHypergeometricCoeff_summable_of_terminates ha)

/-- Consecutive coefficients of the second unity recurrence form an exact telescope. -/
private lemma generalizedHypergeometricCoeff_second_unit_recurrence_telescope (a b c d e : ℂ)
    (hb : LowerParametersRegular {d, d + 1, e, e + 1}) (n : ℕ) :
    generalizedHypergeometricCoeff {a, b, c} {d, e} (n + 1) -
      c * (e - a) / (d * e) *
          generalizedHypergeometricCoeff {a, b + 1, c + 1} {d + 1, e + 1} (n + 1) -
      (d - c) / d * generalizedHypergeometricCoeff {a, b + 1, c} {d + 1, e} (n + 1) =
      a * c / (d * e) * (generalizedHypergeometricCoeff {a + 1, b + 1, c + 1}
          {d + 1, e + 1} (n + 1) -
        generalizedHypergeometricCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} n) := by
  have hd : d ≠ 0 := by simpa using hb d (by simp) 0
  have he : e ≠ 0 := by simpa using hb e (by simp) 0
  have hdP : pochhammer (d + 1) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat (hb (d + 1) (by simp)) n
  have heP : pochhammer (e + 1) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat (hb (e + 1) (by simp)) n
  have hdn : d + 1 + n ≠ 0 := by
    intro hx
    exact hb (d + 1) (by simp) n (by linear_combination hx)
  have hen : e + 1 + n ≠ 0 := by
    intro hx
    exact hb (e + 1) (by simp) n (by linear_combination hx)
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  simp only [pochhammer_succ_left a n, pochhammer_succ_left b n, pochhammer_succ_left c n,
    pochhammer_succ_left d n, pochhammer_succ_left e n]
  simp only [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hd, he, hdP, heP, hdn, hen, hf, hn]
  ring

/-- Raising one regular lower parameter gives a linear relation between coefficients. -/
private lemma generalizedHypergeometricCoeff_lower_add_one (a b c d e : ℂ)
    (hb : LowerParametersRegular {d, e}) (n : ℕ) :
    (d + n) * generalizedHypergeometricCoeff {a, b, c} {d + 1, e} n = d *
        generalizedHypergeometricCoeff {a, b, c} {d, e} n := by
  have hd : d ≠ 0 := by simpa using hb d (by simp) 0
  have hdn : d + n ≠ 0 := by
    intro hx
    exact hb d (by simp) n (by linear_combination hx)
  have hdP : pochhammer d n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat (hb d (by simp)) n
  have heP : pochhammer e n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat (hb e (by simp)) n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp : pochhammer (d + 1) n = pochhammer d n * (d + n) / d := by
    apply (eq_div_iff hd).2
    rw [← pochhammer_succ, pochhammer_succ_left]
    ring
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  rw [hp]
  field_simp [hd, hdn, hdP, heP, hf]

/-- The first unit recurrence is an exact difference of adjacent weighted coefficients. -/
private lemma generalizedHypergeometricCoeff_first_unit_recurrence_telescope (a b c d e : ℂ)
    (hb : LowerParametersRegular {d - 1, d, d + 1, e}) (n : ℕ) :
    (a - d) * (b - d) * (c - d) *
      (generalizedHypergeometricCoeff {a, b, c} {d + 1, e} n -
          generalizedHypergeometricCoeff {a, b, c} {d, e} n) +
      a * b * c * generalizedHypergeometricCoeff {a, b, c} {d, e} n -
      d * (d - 1) * (a + b + c - d - e + 1) *
        (generalizedHypergeometricCoeff {a, b, c} {d, e} n -
            generalizedHypergeometricCoeff {a, b, c} {d - 1, e} n) =
      d * ((n + 1) * (e + n) * generalizedHypergeometricCoeff {a, b, c} {d, e} (n + 1) -
        n * (e + n - 1) * generalizedHypergeometricCoeff {a, b, c} {d, e} n) := by
  have hb0 : LowerParametersRegular {d, e} := by
    intro z hz
    exact hb z (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                     at hz ⊢; tauto)
  have hbm : LowerParametersRegular {d - 1, e} := by
    intro z hz
    exact hb z (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                     at hz ⊢; tauto)
  have hRaise := generalizedHypergeometricCoeff_lower_add_one a b c d e hb0 n
  have hLower := generalizedHypergeometricCoeff_lower_add_one a b c (d - 1) e hbm n
  rw [show d - 1 + 1 = d by ring] at hLower
  have hSucc := generalizedHypergeometricCoeff_succ_mul (a := {a, b, c}) hb0 n
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hSucc
  have hdn : d + (n : ℂ) ≠ 0 := by
    intro hx
    exact hb d (by simp) n (by linear_combination hx)
  apply mul_left_cancel₀ hdn
  linear_combination (a - d) * (b - d) * (c - d) * hRaise +
    - (d + n) * d * (a + b + c - d - e + 1) * hLower - d * hSucc
/-- The weighted boundary coefficient in the first unit recurrence tends to zero. -/
private lemma tendsto_generalizedHypergeometricCoeff_boundary_zero (a b c d e : ℂ)
    (hb : LowerParametersRegular {d, e})
    (hconv : 1 < (d + e - a - b - c).re ∨ IsTerminating {a, b, c}) :
    Tendsto (fun n : ℕ => d * n * (e + n - 1) * generalizedHypergeometricCoeff {a, b, c} {d, e} n)
      atTop (𝓝 0) := by
  have hw := generalizedHypergeometricCoeff_mul_pow_tendsto_zero (a := {a, b, c})
      (b := {d, e}) (by simp) hb 2
    (by
      simpa only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
          Multiset.sum_singleton,
        Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
        show d + e - (a + (b + c)) = d + e - a - b - c by ring] using hconv)
  have hr : Tendsto (fun n : ℕ => d * (1 + (e - 1) / (n : ℂ))) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).add
      (tendsto_const_div_atTop_nhds_zero_nat (e - 1))).const_mul d
  have hm := hr.mul hw
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- The contiguous unity recurrence with convergence of every displayed series. -/
@[dlmf 16.4.E12]
theorem generalizedHypergeometric_3F2_unit_recurrence (a b c d e : ℂ)
    (hb : LowerParametersRegular {d - 1, d, d + 1, e})
    (hconv : 1 < (d + e - a - b - c).re ∨ IsTerminating {a, b, c}) :
    (a - d) * (b - d) * (c - d) *
      (generalizedHypergeometric {a, b, c} {d + 1, e} 1 -
          generalizedHypergeometric {a, b, c} {d, e} 1) +
      a * b * c * generalizedHypergeometric {a, b, c} {d, e} 1 =
    d * (d - 1) * (a + b + c - d - e + 1) *
      (generalizedHypergeometric {a, b, c} {d, e} 1 -
          generalizedHypergeometric {a, b, c} {d - 1, e} 1) := by
  have hb0 : LowerParametersRegular {d, e} := by
    intro z hz
    exact hb z (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                     at hz ⊢; tauto)
  have hbp : LowerParametersRegular {d + 1, e} := by
    intro z hz
    exact hb z (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                     at hz ⊢; tauto)
  have hbm : LowerParametersRegular {d - 1, e} := by
    intro z hz
    exact hb z (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                     at hz ⊢; tauto)
  have hc0 : 0 < (d + e - a - b - c).re ∨ IsTerminating {a, b, c} := by
    rcases hconv with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  have hcp : 0 < (d + 1 + e - a - b - c).re ∨ IsTerminating {a, b, c} := by
    rcases hconv with h | h
    · exact Or.inl (by simp only [add_re, sub_re, one_re] at h ⊢; linarith)
    · exact Or.inr h
  have hcm : 0 < (d - 1 + e - a - b - c).re ∨ IsTerminating {a, b, c} := by
    rcases hconv with h | h
    · exact Or.inl (by simp only [add_re, sub_re, one_re] at h ⊢; linarith)
    · exact Or.inr h
  let P := (a - d) * (b - d) * (c - d)
  let Q := d * (d - 1) * (a + b + c - d - e + 1)
  let C := fun n => P *
      (generalizedHypergeometricCoeff {a, b, c} {d + 1, e} n -
      generalizedHypergeometricCoeff {a, b, c} {d, e} n) +
    a * b * c * generalizedHypergeometricCoeff {a, b, c} {d, e} n -
    Q * (generalizedHypergeometricCoeff {a, b, c} {d, e} n -
        generalizedHypergeometricCoeff {a, b, c} {d - 1, e} n)
  let U := fun n : ℕ => d * n * (e + n - 1) * generalizedHypergeometricCoeff {a, b, c} {d, e} n
  have h0 := hasSum_gen3F2_one hb0 hc0
  have hp := hasSum_gen3F2_one hbp hcp
  have hm := hasSum_gen3F2_one hbm hcm
  have hC := (((hp.sub h0).mul_left P).add (h0.mul_left (a * b * c))).sub
    ((h0.sub hm).mul_left Q)
  change HasSum C _ at hC
  have hsum (N : ℕ) : ∑ n ∈ range N, C n = U N := by
    induction N with
    | zero => simp [U]
    | succ N ih =>
      rw [sum_range_succ, ih]
      have h := generalizedHypergeometricCoeff_first_unit_recurrence_telescope a b c d e hb N
      change C N = _ at h
      rw [h]
      dsimp [U]
      push_cast
      ring
  have hlim := hC.tendsto_sum_nat
  simp_rw [hsum] at hlim
  have heq := tendsto_nhds_unique hlim
      (tendsto_generalizedHypergeometricCoeff_boundary_zero a b c d e hb0 hconv)
  exact sub_eq_zero.mp heq

/-- The second unity recurrence, with the full common convergence half-space. -/
@[dlmf 16.4.E13]
theorem generalizedHypergeometric_3F2_unit_recurrence_two (a b c d e : ℂ)
    (hb : LowerParametersRegular {d, d + 1, e, e + 1})
    (hconv : 0 < (d + e - a - b - c).re) :
    generalizedHypergeometric {a, b, c} {d, e} 1 = c * (e - a) / (d * e) *
      generalizedHypergeometric {a, b + 1, c + 1} {d + 1, e + 1} 1 +
      (d - c) / d * generalizedHypergeometric {a, b + 1, c} {d + 1, e} 1 := by
  have hbparts : (∀ n : ℕ, d ≠ -n) ∧ (∀ n : ℕ, d + 1 ≠ -n) ∧
      (∀ n : ℕ, e ≠ -n) ∧ (∀ n : ℕ, e + 1 ≠ -n) := by
    simpa [LowerParametersRegular] using hb
  have hb0 : LowerParametersRegular {d, e} := by
    simpa [LowerParametersRegular] using And.intro hbparts.1 hbparts.2.2.1
  have hb1 : LowerParametersRegular {d + 1, e + 1} := by
    simpa [LowerParametersRegular] using And.intro hbparts.2.1 hbparts.2.2.2
  have hb2 : LowerParametersRegular {d + 1, e} := by
    simpa [LowerParametersRegular] using And.intro hbparts.2.1 hbparts.2.2.1
  have h0 := hasSum_gen3F2_one hb0 (Or.inl hconv)
  have h1 := hasSum_gen3F2_one (a := a) (b := b + 1) (c := c + 1) hb1
    (Or.inl (by
      convert hconv using 1
      congr 1
      ring))
  have h2 := hasSum_gen3F2_one (a := a) (b := b + 1) (c := c) hb2
    (Or.inl (by
      convert hconv using 1
      congr 1
      ring))
  let C : ℕ → ℂ := fun n => generalizedHypergeometricCoeff {a, b, c} {d, e} n -
    c * (e - a) / (d * e) * generalizedHypergeometricCoeff {a, b + 1, c + 1} {d + 1, e + 1} n -
    (d - c) / d * generalizedHypergeometricCoeff {a, b + 1, c} {d + 1, e} n
  let V : ℕ → ℂ := fun n => a * c / (d * e) *
    generalizedHypergeometricCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} n
  have hC : HasSum C (generalizedHypergeometric {a, b, c} {d, e} 1 - c * (e - a) / (d * e) *
      generalizedHypergeometric {a, b + 1, c + 1} {d + 1, e + 1} 1 -
      (d - c) / d * generalizedHypergeometric {a, b + 1, c} {d + 1, e} 1) :=
    (h0.sub (h1.mul_left _)).sub (h2.mul_left _)
  have hsum (N : ℕ) : ∑ n ∈ range (N + 1), C n = V N := by
    induction N with
    | zero =>
      simp [C, V, generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
      have hd : d ≠ 0 := by simpa using hbparts.1 0
      have he : e ≠ 0 := by simpa using hbparts.2.2.1 0
      field_simp [hd, he]
      ring
    | succ N ih =>
      rw [sum_range_succ, ih]
      dsimp only [C, V]
      rw [generalizedHypergeometricCoeff_second_unit_recurrence_telescope a b c d e hb N]
      ring
  have hv0 := generalizedHypergeometricCoeff_tendsto_zero (a := {a + 1, b + 1, c + 1})
    (b := {d + 1, e + 1}) (by simp) hb1 (Or.inl (by
      simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton, add_re, sub_re, one_re]
      simp only [add_re, sub_re] at hconv
      linarith))
  have hv : Tendsto V atTop (𝓝 0) := by
    simpa only [mul_zero] using hv0.const_mul (a * c / (d * e))
  have hc := (tendsto_add_atTop_iff_nat 1).mpr hC.tendsto_sum_nat
  simp_rw [hsum] at hc
  have heq := tendsto_nhds_unique hc hv
  linear_combination heq

/-- The balanced terminating 4F3 transformation. -/
@[dlmf 16.4.E14]
theorem generalizedHypergeometric_balanced_4F3_transformation (n : ℕ) (a b c d e f : ℂ)
    (hbal : a + b + c - n + 1 = d + e + f)
    (hb : LowerParametersRegular {d, e, f, a - e - n + 1, a - f - n + 1}) :
    generalizedHypergeometricTruncated n {(-n : ℂ), a, b, c} {d, e, f} 1 =
      pochhammer (e - a) n * pochhammer (f - a) n / (pochhammer e n * pochhammer f n) *
        generalizedHypergeometricTruncated n {(-n : ℂ), a, d - b, d - c}
          {d, a - e - n + 1, a - f - n + 1} 1 := by
  have hd : ∀ k : ℕ, d ≠ -k := hb d (by simp)
  have he : ∀ k : ℕ, e ≠ -k := hb e (by simp)
  have hf : ∀ k : ℕ, f ≠ -k := hb f (by simp)
  have he' : ∀ k : ℕ, a - e - n + 1 ≠ -k := hb _ (by simp)
  have hf' : ∀ k : ℕ, a - f - n + 1 ≠ -k := hb _ (by simp)
  have hconv := balanced_4F3_convolution_of_regular a b c e f d he hf hd n
    (by linear_combination hbal)
  simp only [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
      Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, one_pow, mul_one]
  rw [Finset.mul_sum]
  convert hconv using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa using hj
    have hn : n = (n - j) + j := by omega
    have hEa : pochhammer (e - a) n = pochhammer (e - a) (n - j) *
        pochhammer (e - a + ((n - j : ℕ) : ℂ)) j := by
      rw [← pochhammer_add, ← hn]
    have hFa : pochhammer (f - a) n = pochhammer (f - a) (n - j) *
        pochhammer (f - a + ((n - j : ℕ) : ℂ)) j := by
      rw [← pochhammer_add, ← hn]
    have hEn : pochhammer e n = pochhammer e j * pochhammer (e + j) (n - j) := by
      rw [← pochhammer_add, Nat.add_sub_cancel' hj']
    have hFn : pochhammer f n = pochhammer f j * pochhammer (f + j) (n - j) := by
      rw [← pochhammer_add, Nat.add_sub_cancel' hj']
    have hRe : pochhammer (a - e - n + 1) j = (-1) ^ j *
        pochhammer (e - a + ((n - j : ℕ) : ℂ)) j := by
      rw [← pochhammer_reflect]; congr 1; push_cast [Nat.cast_sub hj']; ring
    have hRf : pochhammer (a - f - n + 1) j = (-1) ^ j *
        pochhammer (f - a + ((n - j : ℕ) : ℂ)) j := by
      rw [← pochhammer_reflect]; congr 1; push_cast [Nat.cast_sub hj']; ring
    have h1 := pochhammer_ne_zero_of_not_neg_nat he j
    have h2 := pochhammer_ne_zero_of_not_neg_nat hf j
    have h3 := pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat he j) (n - j)
    have h4 := pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat hf j) (n - j)
    have h5 := pochhammer_ne_zero_of_not_neg_nat he' j
    have h6 := pochhammer_ne_zero_of_not_neg_nat hf' j
    have h7 := pochhammer_ne_zero_of_not_neg_nat hd j
    rw [hRe] at h5
    rw [hRf] at h6
    have h5' := right_ne_zero_of_mul h5
    have h6' := right_ne_zero_of_mul h6
    have h9 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h8 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [hEa, hFa, hEn, hFn, hRe, hRf]
    have hs : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
    field_simp
    rw [hs]
    ring

/-- Saalschütz's sum in the form that expands the polynomial `(x+k)_n (y+k)_n` in the basis
`(-k)_j (a+k)_j`, for `x + y = a + 1 - n`. -/
private theorem WhippleLeft.saalschutz (n k : ℕ) (a x y : ℂ) (hxy : x + y = a + 1 - n)
    (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) (hy : ∀ m : ℕ, y ≠ -(m : ℂ)) :
    pochhammer (x + k) n * pochhammer (y + k) n / (pochhammer x n * pochhammer y n) =
      ∑ j ∈ range (n + 1), pochhammer (-(n : ℂ)) j * pochhammer (-(k : ℂ)) j *
        pochhammer (a + k) j / (pochhammer x j * pochhammer y j * j.factorial) := by
  have hy' : 1 + -(k : ℂ) + (a + k) - x - n = y := by linear_combination -hxy
  have h := pfaff_saalschutz n (a := -(k : ℂ)) (b := a + k) hx
    (by rw [hy']; exact pochhammer_ne_zero_of_not_neg_nat hy n)
  rw [hy'] at h
  rw [h, show x - (a + k) = 1 - (y + k) - n by linear_combination hxy,
    show x - -(k : ℂ) - (a + k) = 1 - y - n by linear_combination hxy, pochhammer_reflect,
    pochhammer_reflect, sub_neg_eq_add]
  have := pochhammer_ne_zero_of_not_neg_nat hy n
  have h1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- The factor that turns the `j`-th shifted very-well-poised `₅F₄` coefficient back into the
weighted original one. -/
private noncomputable def WhippleLeft.factor (a d e f : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * (pochhammer a j * pochhammer (a + j) j) * pochhammer (a / 2 + 1) j *
    pochhammer d j * pochhammer e j * pochhammer f j /
    (pochhammer (a / 2) j * pochhammer (a - d + 1) j * pochhammer (a - e + 1) j *
      pochhammer (a - f + 1) j)

/-- Multiplying the very-well-poised `₅F₄` coefficient by `(-k)_j (a+k)_j` shifts all its
parameters. -/
private theorem WhippleLeft.coeff_shift (a d e f : ℂ) (i j : ℕ) :
    pochhammer (-((i + j : ℕ) : ℂ)) j * pochhammer (a + (i + j : ℕ)) j *
      generalizedHypergeometricCoeff {a, a / 2 + 1, d, e, f}
        {a / 2, a - d + 1, a - e + 1, a - f + 1} (i + j) =
    WhippleLeft.factor a d e f j * generalizedHypergeometricCoeff
      {a + 2 * j, (a + 2 * j) / 2 + 1, d + j, e + j, f + j}
      {(a + 2 * j) / 2, a + 2 * j - (d + j) + 1, a + 2 * j - (e + j) + 1,
        a + 2 * j - (f + j) + 1} i := by
  have hfac : ((i + j).factorial : ℂ) = i.factorial * pochhammer (1 + i) j := by
    rw [← pochhammer_nat_one, ← pochhammer_nat_one, pochhammer_add]
  have hneg : pochhammer (-((i + j : ℕ) : ℂ)) j = (-1) ^ j * pochhammer (1 + i) j := by
    rw [← pochhammer_reflect]; congr 1; push_cast; ring
  have hpos : pochhammer (1 + (i : ℂ)) j ≠ 0 := by
    rw [show (1 + (i : ℂ)) = ((1 + i : ℕ) : ℂ) by push_cast; ring]
    exact pochhammer_ne_zero_of_not_neg_nat (fun m h => by
      have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) j
  have ha : pochhammer (a + (i + j : ℕ)) j * pochhammer (a + j) i =
      pochhammer (a + j) j * pochhammer (a + 2 * j) i := by
    have e1 := pochhammer_add (a + j) i j
    have e2 := pochhammer_add (a + j) j i
    rw [add_comm i j, e2, show a + (j : ℂ) + (j : ℂ) = a + 2 * j by ring,
      show a + (j : ℂ) + (i : ℂ) = a + ((i + j : ℕ) : ℂ) by push_cast; ring] at e1
    linear_combination -e1
  rw [show (a + 2 * j) / 2 + 1 = a / 2 + 1 + j by ring, show (a + 2 * j) / 2 = a / 2 + j by ring,
    show a + 2 * (j : ℂ) - (d + j) + 1 = a - d + 1 + j by ring,
    show a + 2 * (j : ℂ) - (e + j) + 1 = a - e + 1 + j by ring,
    show a + 2 * (j : ℂ) - (f + j) + 1 = a - f + 1 + j by ring]
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, WhippleLeft.factor,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [add_comm i j]
  simp only [pochhammer_add]
  rw [add_comm j i, hfac, hneg]
  simp only [div_eq_mul_inv, mul_inv]
  have hc : pochhammer (1 + (i : ℂ)) j * (pochhammer (1 + (i : ℂ)) j)⁻¹ = 1 :=
    mul_inv_cancel₀ hpos
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = (-1) ^ j * pochhammer a j * pochhammer (a / 2 + 1) j *
      pochhammer d j * pochhammer e j * pochhammer f j * (pochhammer (a / 2 + 1 + j) i *
      pochhammer (d + j) i * pochhammer (e + j) i * pochhammer (f + j) i) *
    ((pochhammer (a / 2) j)⁻¹ * (pochhammer (a / 2 + j) i)⁻¹ * (pochhammer (a - d + 1) j)⁻¹ *
      (pochhammer (a - d + 1 + j) i)⁻¹ * (pochhammer (a - e + 1) j)⁻¹ *
      (pochhammer (a - e + 1 + j) i)⁻¹ * (pochhammer (a - f + 1) j)⁻¹ *
      (pochhammer (a - f + 1 + j) i)⁻¹ * ((i.factorial : ℂ))⁻¹) := ⟨_, rfl⟩
  linear_combination (norm := skip)
    R * (pochhammer (a + (i + j : ℕ)) j * pochhammer (a + j) i) * hc + R * ha
  rw [hR]
  ring_nf

/-- `(x + n)_k / (x)_k = (x + k)_n / (x)_n`. -/
private theorem WhippleLeft.pochhammer_shift_ratio (x : ℂ) (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) (n k : ℕ) :
    pochhammer (x + n) k / pochhammer x k = pochhammer (x + k) n / pochhammer x n := by
  have h1 := pochhammer_add x n k
  have h2 := pochhammer_add x k n
  rw [add_comm k n, h1] at h2
  have := pochhammer_ne_zero_of_not_neg_nat hx k
  have := pochhammer_ne_zero_of_not_neg_nat hx n
  rw [div_eq_div_iff (by assumption) (by assumption)]
  linear_combination h2

/-- With `a - b - c + 1 = -n`, the very-well-poised `₇F₆` coefficient is the very-well-poised
`₅F₄` coefficient times a polynomial of degree `2n` in `k`. -/
private theorem WhippleLeft.coeff_seven (n k : ℕ) (a b c d e f : ℂ) (hn : a - b - c + 1 = -n)
    (hx : ∀ m : ℕ, a - b + 1 ≠ -(m : ℂ)) (hy : ∀ m : ℕ, a - c + 1 ≠ -(m : ℂ)) :
    generalizedHypergeometricCoeff {a, a / 2 + 1, b, c, d, e, f}
        {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} k =
      generalizedHypergeometricCoeff {a, a / 2 + 1, d, e, f}
        {a / 2, a - d + 1, a - e + 1, a - f + 1} k *
      (pochhammer (a - b + 1 + k) n * pochhammer (a - c + 1 + k) n /
        (pochhammer (a - b + 1) n * pochhammer (a - c + 1) n)) := by
  have hc := WhippleLeft.pochhammer_shift_ratio _ hx n k
  have hb := WhippleLeft.pochhammer_shift_ratio _ hy n k
  rw [show a - b + 1 + n = c by linear_combination hn] at hc
  rw [show a - c + 1 + n = b by linear_combination hn] at hb
  rw [mul_div_mul_comm, ← hc, ← hb]
  simp only [generalizedHypergeometricCoeff, pochhammerProduct,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `Γ(x + k) = (x)_k Γ(x)` away from the poles. -/
private theorem WhippleLeft.Gamma_add_nat_eq {x : ℂ} (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) (k : ℕ) :
    Gamma (x + k) = pochhammer x k * Gamma x := by
  rw [pochhammer, ← Gamma_add_nat_div_Gamma_eq x hx, div_mul_cancel₀ _ (Gamma_ne_zero hx)]

/-- The very-well-poised factor: `(a)_{2j} (a/2+1)_j = (a/2)_j (a+1)_{2j}`. -/
private theorem WhippleLeft.pochhammer_vwp (a : ℂ) (ha : a ≠ 0) (j : ℕ) :
    pochhammer a (2 * j) * pochhammer (a / 2 + 1) j =
      pochhammer (a / 2) j * pochhammer (a + 1) (2 * j) := by
  have h1 := pochhammer_succ (a / 2) j
  have h2 := pochhammer_succ_left (a / 2) j
  have h3 := pochhammer_succ a (2 * j)
  have h4 := pochhammer_succ_left a (2 * j)
  rw [h1] at h2
  rw [h3] at h4
  have hP : pochhammer (a / 2 + 1) j = pochhammer (a / 2) j * (a / 2 + j) / (a / 2) := by
    rw [h2]; field_simp
  have hQ : pochhammer (a + 1) (2 * j) = pochhammer a (2 * j) * (a + (2 * j : ℕ)) / a := by
    rw [h4]; field_simp
  rw [hP, hQ]
  push_cast
  field_simp

/-- The field identity behind `WhippleLeft.term_eq`. -/
private theorem WhippleLeft.field_identity {P1 P2 P3 P4 P5 P6 P8 F : ℂ} (n1 : P1 ≠ 0) (n2 : P2 ≠ 0)
    (n3 : P3 ≠ 0) (n4 : P4 ≠ 0) (n5 : P5 ≠ 0) (n6 : P6 ≠ 0) (n8 : P8 ≠ 0)
    {Q0 Q1 Q2 S Pd Pe Pf G1 G2 G3 G4 G5 G6 G7 G8 : ℂ} :
    Q0 / (Q1 * Q2 * F) *
      (S * (P6 * P4 / P8) * P8 * Pd * Pe * Pf / (P6 * P1 * P2 * P3) *
        (P1 * G1 * (P2 * G2) * (P3 * G3) * G4 / (P4 * G5 * G6 * G7 * G8))) =
    G1 * G2 * G3 * (S * P5 * G4) / (G5 * G6 * G7 * G8) *
      (Q0 * (Pd * (Pe * Pf)) / (Q1 * (Q2 * P5) * F)) := by
  simp only [div_eq_mul_inv, mul_inv]
  have e1 := mul_inv_cancel₀ n1
  have e2 := mul_inv_cancel₀ n2
  have e3 := mul_inv_cancel₀ n3
  have e4 := mul_inv_cancel₀ n4
  have e5 := mul_inv_cancel₀ n5
  have e6 := mul_inv_cancel₀ n6
  have e8 := mul_inv_cancel₀ n8
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = Q0 * Q1⁻¹ * Q2⁻¹ * F⁻¹ * S * Pd * Pe * Pf * (G1 * G2 * G3 * G4) *
      (G5⁻¹ * G6⁻¹ * G7⁻¹ * G8⁻¹) := ⟨_, rfl⟩
  linear_combination (norm := skip) M * e6 + M * (P6 * P6⁻¹) * e4 +
    M * (P6 * P6⁻¹) * (P4 * P4⁻¹) * e8 + M * (P6 * P6⁻¹) * (P4 * P4⁻¹) * (P8 * P8⁻¹) * e1 +
    M * (P6 * P6⁻¹) * (P4 * P4⁻¹) * (P8 * P8⁻¹) * (P1 * P1⁻¹) * e2 +
    M * (P6 * P6⁻¹) * (P4 * P4⁻¹) * (P8 * P8⁻¹) * (P1 * P1⁻¹) * (P2 * P2⁻¹) * e3 - M * e5
  rw [hM]
  ring

/-- The `j`-th term of the expansion: Saalschütz coefficient, shift factor and the shifted Dougall
value combine to the prefactor times the `j`-th term of the terminating `₄F₃(1)`. -/
private theorem WhippleLeft.term_eq (n j : ℕ) (a b c d e f : ℂ) (hn : a - b - c + 1 = -n)
    (ha : a ≠ 0) (ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ))
    (hd : ∀ m : ℕ, a - d + 1 ≠ -(m : ℂ)) (he : ∀ m : ℕ, a - e + 1 ≠ -(m : ℂ))
    (hf : ∀ m : ℕ, a - f + 1 ≠ -(m : ℂ)) (hs : ∀ m : ℕ, a - d - e - f + 1 - j ≠ -(m : ℂ))
    (hD : ∀ m : ℕ, d + e + f - a ≠ -(m : ℂ)) (ha2 : ∀ m : ℕ, a / 2 ≠ -(m : ℂ)) :
    pochhammer (-(n : ℂ)) j / (pochhammer (a - b + 1) j * pochhammer (a - c + 1) j * j.factorial) *
      (WhippleLeft.factor a d e f j *
        (Gamma (a + 2 * j - (d + j) + 1) * Gamma (a + 2 * j - (e + j) + 1) *
          Gamma (a + 2 * j - (f + j) + 1) * Gamma (a + 2 * j - (d + j) - (e + j) - (f + j) + 1) /
        (Gamma (a + 2 * j + 1) * Gamma (a + 2 * j - (d + j) - (e + j) + 1) *
          Gamma (a + 2 * j - (d + j) - (f + j) + 1) *
          Gamma (a + 2 * j - (e + j) - (f + j) + 1)))) =
    Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - f + 1) * Gamma (a - d - e - f + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) * Gamma (a - d - f + 1) * Gamma (a - e - f + 1)) *
      generalizedHypergeometricCoeff {a - b - c + 1, d, e, f}
        {a - b + 1, a - c + 1, d + e + f - a} j := by
  rw [show a + 2 * (j : ℂ) - (d + j) + 1 = a - d + 1 + j by ring,
    show a + 2 * (j : ℂ) - (e + j) + 1 = a - e + 1 + j by ring,
    show a + 2 * (j : ℂ) - (f + j) + 1 = a - f + 1 + j by ring,
    show a + 2 * (j : ℂ) - (d + j) - (e + j) - (f + j) + 1 = a - d - e - f + 1 - j by ring,
    show a + 2 * (j : ℂ) + 1 = a + 1 + ((2 * j : ℕ) : ℂ) by push_cast; ring,
    show a + 2 * (j : ℂ) - (d + j) - (e + j) + 1 = a - d - e + 1 by ring,
    show a + 2 * (j : ℂ) - (d + j) - (f + j) + 1 = a - d - f + 1 by ring,
    show a + 2 * (j : ℂ) - (e + j) - (f + j) + 1 = a - e - f + 1 by ring,
    show a - d - e - f + 1 = a - d - e - f + 1 - j + j by ring, hn, add_sub_cancel_right]
  rw [WhippleLeft.Gamma_add_nat_eq hd, WhippleLeft.Gamma_add_nat_eq he,
    WhippleLeft.Gamma_add_nat_eq hf, WhippleLeft.Gamma_add_nat_eq ha1,
    WhippleLeft.Gamma_add_nat_eq hs]
  have hrefl : pochhammer (a - d - e - f + 1 - j) j = (-1) ^ j * pochhammer (d + e + f - a) j := by
    rw [← pochhammer_reflect]; congr 1; ring
  have hvwp := WhippleLeft.pochhammer_vwp a ha j
  have h2j : pochhammer a j * pochhammer (a + j) j = pochhammer a (2 * j) := by
    rw [two_mul, pochhammer_add]
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, WhippleLeft.factor,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [hrefl, h2j]
  have n1 := pochhammer_ne_zero_of_not_neg_nat hd j
  have n2 := pochhammer_ne_zero_of_not_neg_nat he j
  have n3 := pochhammer_ne_zero_of_not_neg_nat hf j
  have n4 := pochhammer_ne_zero_of_not_neg_nat ha1 (2 * j)
  have n5 := pochhammer_ne_zero_of_not_neg_nat hD j
  have n6 := pochhammer_ne_zero_of_not_neg_nat ha2 j
  have n8 : pochhammer (a / 2 + 1) j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (fun m h => ha2 (m + 1)
      (by push_cast; linear_combination h)) j
  have hP : pochhammer a (2 * j) = pochhammer (a / 2) j * pochhammer (a + 1) (2 * j) /
      pochhammer (a / 2 + 1) j := by
    rw [eq_div_iff n8, hvwp]
  rw [hP]
  exact WhippleLeft.field_identity n1 n2 n3 n4 n5 n6 n8

/-- The weighted very-well-poised `₅F₄` series `Σ (-k)_j (a+k)_j T(k)` sums to the shift factor
times the shifted series. -/
private theorem WhippleLeft.hasSum_weighted (a d e f : ℂ) (j : ℕ) {V : ℂ}
    (hV : HasSum (fun i => generalizedHypergeometricCoeff
      {a + 2 * j, (a + 2 * j) / 2 + 1, d + j, e + j, f + j}
      {(a + 2 * j) / 2, a + 2 * j - (d + j) + 1, a + 2 * j - (e + j) + 1,
        a + 2 * j - (f + j) + 1} i) V) :
    HasSum (fun k : ℕ => pochhammer (-(k : ℂ)) j * pochhammer (a + k) j *
      generalizedHypergeometricCoeff {a, a / 2 + 1, d, e, f}
        {a / 2, a - d + 1, a - e + 1, a - f + 1} k) (WhippleLeft.factor a d e f j * V) := by
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ k ∈ range j, pochhammer (-(k : ℂ)) j * pochhammer (a + k) j *
      generalizedHypergeometricCoeff {a, a / 2 + 1, d, e, f}
        {a / 2, a - d + 1, a - e + 1, a - f + 1} k = 0 :=
    sum_eq_zero fun k hk => by rw [pochhammer_neg_nat_eq_zero (mem_range.mp hk)]; ring
  rw [h0, sub_zero]
  exact (hV.mul_left _).congr_fun fun i => by
    simp only [Nat.cast_add]
    rw [← Nat.cast_add, WhippleLeft.coeff_shift]

/-- Dougall's sum for the `j`-th shifted very-well-poised `₅F₄`. -/
private theorem WhippleLeft.hasSum_dougall_shift (a d e f : ℂ) (j : ℕ)
    (ha2 : ∀ m : ℕ, a / 2 ≠ -(m : ℂ)) (hd : ∀ m : ℕ, a - d + 1 ≠ -(m : ℂ))
    (he : ∀ m : ℕ, a - e + 1 ≠ -(m : ℂ)) (hf : ∀ m : ℕ, a - f + 1 ≠ -(m : ℂ))
    (hs : (j : ℝ) < (a - d - e - f + 1).re) :
    HasSum (fun i => generalizedHypergeometricCoeff
      {a + 2 * j, (a + 2 * j) / 2 + 1, d + j, e + j, f + j}
      {(a + 2 * j) / 2, a + 2 * j - (d + j) + 1, a + 2 * j - (e + j) + 1,
        a + 2 * j - (f + j) + 1} i)
      (Gamma (a + 2 * j - (d + j) + 1) * Gamma (a + 2 * j - (e + j) + 1) *
        Gamma (a + 2 * j - (f + j) + 1) * Gamma (a + 2 * j - (d + j) - (e + j) - (f + j) + 1) /
      (Gamma (a + 2 * j + 1) * Gamma (a + 2 * j - (d + j) - (e + j) + 1) *
        Gamma (a + 2 * j - (d + j) - (f + j) + 1) *
          Gamma (a + 2 * j - (e + j) - (f + j) + 1))) := by
  have hreg : LowerParametersRegular {(a + 2 * j) / 2, a + 2 * j - (d + j) + 1,
      a + 2 * j - (e + j) + 1, a + 2 * j - (f + j) + 1} := fun z hz => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · intro m h; exact ha2 (m + j) (by push_cast; linear_combination h)
    · intro m h; exact hd (m + j) (by push_cast; linear_combination h)
    · intro m h; exact he (m + j) (by push_cast; linear_combination h)
    · intro m h; exact hf (m + j) (by push_cast; linear_combination h)
  have hex : 0 < (parameterExcess {a + 2 * j, (a + 2 * j) / 2 + 1, d + j, e + j, f + j}
      {(a + 2 * j) / 2, a + 2 * j - (d + j) + 1, a + 2 * j - (e + j) + 1,
        a + 2 * j - (f + j) + 1}).re := by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton]
    simp only [sub_re, add_re, one_re, mul_re, div_re, natCast_re, natCast_im] at hs ⊢
    norm_num at hs ⊢
    linarith
  have h1 := generalizedHypergeometric_one_hasSum (by simp) hreg hex
  rwa [generalizedHypergeometric_dougall_5F4_sum (a + 2 * j) (d + j) (e + j) (f + j)
    (by simpa only [Multiset.insert_eq_cons] using hreg) (by
      simp only [sub_re, add_re, one_re, mul_re, natCast_re, natCast_im] at hs ⊢
      norm_num at hs ⊢
      linarith)] at h1

/-- At a pole `a + 1 = -m` (with `a/2` regular) every term of the expansion vanishes: either
`(a)_{2j} = 0` or the shifted Dougall value has the factor `1/Γ(a + 2j + 1) = 0`. -/
private theorem WhippleLeft.term_eq_zero_of_pole (a d e f : ℂ) (j m : ℕ)
    (ha2 : ∀ m : ℕ, a / 2 ≠ -(m : ℂ)) (hm : a + 1 = -(m : ℂ)) :
    WhippleLeft.factor a d e f j * (Gamma (a + 2 * j - (d + j) + 1) *
        Gamma (a + 2 * j - (e + j) + 1) *
        Gamma (a + 2 * j - (f + j) + 1) * Gamma (a + 2 * j - (d + j) - (e + j) - (f + j) + 1) /
      (Gamma (a + 2 * j + 1) * Gamma (a + 2 * j - (d + j) - (e + j) + 1) *
        Gamma (a + 2 * j - (d + j) - (f + j) + 1) *
          Gamma (a + 2 * j - (e + j) - (f + j) + 1))) = 0 := by
  by_cases h2j : 2 * j ≤ m
  · rw [show a + 2 * (j : ℂ) + 1 = -((m - 2 * j : ℕ) : ℂ) by
      push_cast [Nat.cast_sub h2j]; linear_combination hm, Gamma_neg_nat_eq_zero]
    simp
  · have hlt : m + 1 < 2 * j := by
      rcases Nat.lt_or_ge (m + 1) (2 * j) with h | h
      · exact h
      · exfalso
        exact ha2 j (by
          have : m + 1 = 2 * j := by omega
          have hc : ((m : ℂ) + 1) = 2 * j := by exact_mod_cast this
          linear_combination hm / 2 - hc / 2)
    have hz : pochhammer a j * pochhammer (a + j) j = 0 := by
      rw [← pochhammer_add, ← two_mul, show a = -((m + 1 : ℕ) : ℂ) by
        push_cast; linear_combination hm]
      exact pochhammer_neg_nat_eq_zero hlt
    simp only [WhippleLeft.factor, hz]
    simp

/-- Whipple transformation when the right side terminates through the transformed first upper
parameter and the left converges absolutely. -/
@[dlmf 16.4.E15]
theorem generalizedHypergeometric_whipple_nonterminating_left (n : ℕ) (a b c d e f : ℂ)
    (hn : a - b - c + 1 = -n)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1,
      d + e + f - a}) (hconv : 0 < (2 * a + 2 - b - c - d - e - f).re) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} 1 =
      Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - f + 1) *
      Gamma (a - d - e - f + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) *
        Gamma (a - d - f + 1) * Gamma (a - e - f + 1)) *
      generalizedHypergeometricTruncated n {a - b - c + 1, d, e, f}
        {a - b + 1, a - c + 1, d + e + f - a} 1 := by
  have ha2 : ∀ m : ℕ, a / 2 ≠ -(m : ℂ) := hb _ (by simp)
  have hx : ∀ m : ℕ, a - b + 1 ≠ -(m : ℂ) := hb _ (by simp)
  have hy : ∀ m : ℕ, a - c + 1 ≠ -(m : ℂ) := hb _ (by simp)
  have hd : ∀ m : ℕ, a - d + 1 ≠ -(m : ℂ) := hb _ (by simp)
  have he : ∀ m : ℕ, a - e + 1 ≠ -(m : ℂ) := hb _ (by simp)
  have hf : ∀ m : ℕ, a - f + 1 ≠ -(m : ℂ) := hb _ (by simp)
  have hD : ∀ m : ℕ, d + e + f - a ≠ -(m : ℂ) := hb _ (by simp)
  have ha : a ≠ 0 := fun h => ha2 0 (by simp [h])
  have hs : (n : ℝ) < (a - d - e - f + 1).re := by
    have h := congrArg re hn
    simp only [sub_re, add_re, one_re, neg_re, natCast_re] at h
    simp only [sub_re, add_re, one_re, mul_re] at hconv ⊢
    norm_num at hconv
    linarith
  have hcoef (k : ℕ) : generalizedHypergeometricCoeff {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} k =
      ∑ j ∈ range (n + 1), pochhammer (-(n : ℂ)) j /
        (pochhammer (a - b + 1) j * pochhammer (a - c + 1) j * j.factorial) *
        (pochhammer (-(k : ℂ)) j * pochhammer (a + k) j *
          generalizedHypergeometricCoeff {a, a / 2 + 1, d, e, f}
            {a / 2, a - d + 1, a - e + 1, a - f + 1} k) := by
    rw [WhippleLeft.coeff_seven n k a b c d e f hn hx hy,
      WhippleLeft.saalschutz n k a (a - b + 1) (a - c + 1) (by linear_combination hn) hx hy,
      Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hsum := (hasSum_sum (s := range (n + 1)) fun j hj =>
    (WhippleLeft.hasSum_weighted a d e f j (WhippleLeft.hasSum_dougall_shift a d e f j ha2 hd he hf
      (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)) hs))).mul_left
      (pochhammer (-(n : ℂ)) j /
        (pochhammer (a - b + 1) j * pochhammer (a - c + 1) j * j.factorial)))
  have hreg7 : LowerParametersRegular
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} := fun z hz => hb z (by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz ⊢
    tauto)
  have hex7 : 0 < (parameterExcess {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1}).re := by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton]
    simp only [sub_re, add_re, one_re, mul_re, div_re] at hconv ⊢
    norm_num at hconv ⊢
    linarith
  have hL := generalizedHypergeometric_one_hasSum (by simp) hreg7 hex7
  rw [hL.unique (hsum.congr_fun hcoef)]
  by_cases hpole : ∃ m : ℕ, a + 1 = -(m : ℂ)
  · -- at a pole of `Γ(a + 1)` both sides vanish
    obtain ⟨m, hm⟩ := hpole
    rw [hm, Gamma_neg_nat_eq_zero]
    simp only [zero_mul, div_zero]
    exact sum_eq_zero fun j _ => by
      rw [WhippleLeft.term_eq_zero_of_pole a d e f j m ha2 hm, mul_zero]
  · push Not at hpole
    rw [generalizedHypergeometricTruncated, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjr : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [one_pow, mul_one]
    exact WhippleLeft.term_eq n j a b c d e f hn ha hpole hd he hf (fun m h => by
      have h' := congrArg re h
      simp only [sub_re, add_re, one_re, neg_re, natCast_re] at h' hs
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hD ha2

/-- Normalized Dougall bilateral sum in its full absolute convergence region. -/
@[dlmf 16.4.E17]
theorem generalizedHypergeometric_dougall_bilateral (a b c d : ℂ) (ha : ∀ k : ℤ, a ≠ k)
    (hb : ∀ k : ℤ, b ≠ k)
    (hcd : LowerParametersRegular {c, d}) (hconv : 1 < (c + d - a - b).re) :
    bilateralHypergeometric {a, b} {c, d} 1 =
      Gamma c * Gamma d * Gamma (1 - a) * Gamma (1 - b) * Gamma (c + d - a - b - 1) /
      (Gamma (c - a) * Gamma (d - a) * Gamma (c - b) * Gamma (d - b)) := by
  have ha' : ∀ j : ℕ, a ≠ -(j : ℂ) := fun j hj => ha (-(j : ℤ)) (by simpa using hj)
  have hb' : ∀ j : ℕ, b ≠ -(j : ℂ) := fun j hj => hb (-(j : ℤ)) (by simpa using hj)
  have hc' : ∀ j : ℕ, c ≠ -(j : ℂ) := hcd c (by simp)
  have hd' : ∀ j : ℕ, d ≠ -(j : ℂ) := hcd d (by simp)
  have hGa := Complex.Gamma_ne_zero ha'
  have hGb := Complex.Gamma_ne_zero hb'
  have hGc := Complex.Gamma_ne_zero hc'
  have hGd := Complex.Gamma_ne_zero hd'
  have hterm (n : ℤ) : bilateralHypergeometricCoeff {a, b} {c, d} n * (1 : ℂ) ^ n =
      Gamma c * Gamma d / (Gamma a * Gamma b) *
        (Gamma (a + n) * Gamma (b + n) / (Gamma (c + n) * Gamma (d + n))) := by
    simp only [bilateralHypergeometricCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, one_zpow,
      mul_one, pochhammerOfInt_eq_Gamma_div ha', pochhammerOfInt_eq_Gamma_div hb',
      pochhammerOfInt_eq_Gamma_div hc', pochhammerOfInt_eq_Gamma_div hd']
    field_simp
  have hconv' : 1 + (a + b).re < (c + d).re := by
    simp only [Complex.sub_re, Complex.add_re] at hconv ⊢
    linarith
  unfold bilateralHypergeometric
  simp_rw [hterm]
  -- Restore the existing proved Gamma-form sum before changing its normalization.
  rw [tsum_mul_left, dougall_bilateral ha hb hconv']
  have hπ : (Real.pi : ℂ) ^ 2 * Gamma (c + d - a - b - 1) /
      (Complex.sin (Real.pi * a) * Complex.sin (Real.pi * b) *
        Gamma (c - a) * Gamma (d - a) * Gamma (c - b) * Gamma (d - b)) =
      (Real.pi / Complex.sin (Real.pi * a)) * (Real.pi / Complex.sin (Real.pi * b)) *
        Gamma (c + d - a - b - 1) /
          (Gamma (c - a) * Gamma (d - a) * Gamma (c - b) * Gamma (d - b)) := by
    simp only [pow_two, div_eq_mul_inv, mul_inv]
    ring
  rw [hπ, ← Complex.Gamma_mul_Gamma_one_sub a, ← Complex.Gamma_mul_Gamma_one_sub b]
  field_simp

/-- `Γ(x + m) / Γ(x) = (x)_m` whenever `x + m` is not a pole, including the poles of `Γ(x)`. -/
private theorem Gamma_add_nat_div_Gamma {x : ℂ} {m : ℕ} (hx : ∀ j : ℕ, x + m ≠ -j) :
    Gamma (x + m) / Gamma x = pochhammer x m := by
  have h : pochhammer x m * (Gamma (x + m))⁻¹ = (Gamma x)⁻¹ := by
    clear hx
    induction m with
    | zero => simp [pochhammer_zero]
    | succ r ih =>
      have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x + r)
      rw [pochhammer_succ, Nat.cast_succ, ← add_assoc, mul_assoc, ← h, ih]
  have hG := Complex.Gamma_ne_zero hx
  rw [div_eq_mul_inv, ← h]
  field_simp

/-- A shift of a regular parameter by a natural number is regular. -/
private theorem add_nat_ne_neg_nat {x : ℂ} (hx : ∀ j : ℕ, x ≠ -j) (m : ℕ) :
    ∀ j : ℕ, x + m ≠ -j := fun j h => hx (j + m) (by push_cast; linear_combination h)

/-- Whipple's transformation (16.4.15) when the third free upper parameter is `-m`. -/
private theorem whipple_general_of_neg_nat (m : ℕ) (a b c d e : ℂ)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1,
      a - -(m : ℂ) + 1, d + e + -(m : ℂ) - a})
    (hnum : LowerParametersRegular {a - d - e - -(m : ℂ) + 1}) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d, e, -(m : ℂ)}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - -(m : ℂ) + 1} 1 =
      Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - -(m : ℂ) + 1) *
      Gamma (a - d - e - -(m : ℂ) + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) *
        Gamma (a - d - -(m : ℂ) + 1) * Gamma (a - e - -(m : ℂ) + 1)) *
      generalizedHypergeometric {a - b - c + 1, d, e, -(m : ℂ)}
          {a - b + 1, a - c + 1, d + e + -(m : ℂ) - a} 1 := by
  have hreg7 : LowerParametersRegular
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - -(m : ℂ) + 1} := fun x hx =>
    hb x (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
      tauto)
  have hreg3 : LowerParametersRegular {a - b + 1, a - c + 1, d + e + -(m : ℂ) - a} :=
    fun x hx => hb x (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
      tauto)
  rw [generalizedHypergeometric_eq_finite hreg7 (m := m) (by simp) 1,
    generalizedHypergeometric_eq_finite hreg3 (m := m) (by simp) 1]
  have hA : ∀ j : ℕ, a + m + 1 ≠ -j := by
    have := hb (a - -(m : ℂ) + 1) (by simp)
    intro j hj; exact this j (by linear_combination hj)
  have hY : ∀ j : ℕ, d + e - a - m ≠ -j := by
    have := hb (d + e + -(m : ℂ) - a) (by simp)
    intro j hj; exact this j (by linear_combination hj)
  have hW := whipple_7F6 (a := a) (b := b) (c := c) (d := d) (e := e) m (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hA
    · exact hY)
  have hd := hb (a - d + 1) (by simp)
  have he := hb (a - e + 1) (by simp)
  have hG : Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - -(m : ℂ) + 1) *
      Gamma (a - d - e - -(m : ℂ) + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) *
        Gamma (a - d - -(m : ℂ) + 1) * Gamma (a - e - -(m : ℂ) + 1)) =
      pochhammer (a + 1) m * pochhammer (a - d - e + 1) m /
        (pochhammer (a - d + 1) m * pochhammer (a - e + 1) m) := by
    rw [show a - -(m : ℂ) + 1 = a + 1 + m by ring,
      show a - d - e - -(m : ℂ) + 1 = a - d - e + 1 + m by ring,
      show a - d - -(m : ℂ) + 1 = a - d + 1 + m by ring,
      show a - e - -(m : ℂ) + 1 = a - e + 1 + m by ring,
      ← Gamma_add_nat_div_Gamma (x := a + 1) (fun j hj => hA j (by linear_combination hj)),
      ← Gamma_add_nat_div_Gamma (x := a - d - e + 1) (fun j hj =>
        hnum (a - d - e - -(m : ℂ) + 1) (by simp) j (by linear_combination hj)),
      ← Gamma_add_nat_div_Gamma (add_nat_ne_neg_nat hd m),
      ← Gamma_add_nat_div_Gamma (add_nat_ne_neg_nat he m)]
    have h1 := Complex.Gamma_ne_zero hd
    have h2 := Complex.Gamma_ne_zero he
    field_simp
  rw [hG]
  unfold generalizedHypergeometricTruncated
  convert hW using 2
  · simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      one_pow, mul_one]
    rw [show a - -(m : ℂ) + 1 = a + m + 1 by ring]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      one_pow, mul_one]
    rw [show d + e + -(m : ℂ) - a = d + e - a - m by ring]
    ring
/-- `(-1)^(k - j) = (-1)^k (-1)^j` for `j ≤ k`. -/
private theorem neg_one_pow_sub_eq {k j : ℕ} (hj : j ≤ k) :
    (-1 : ℂ) ^ (k - j) = (-1) ^ k * (-1) ^ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, pow_add,
    show (-1 : ℂ) ^ j * (-1) ^ i * (-1) ^ j = (-1) ^ i * ((-1) * (-1)) ^ j by rw [mul_pow]; ring]
  norm_num

/-- `(-k)_(k-j) / (k-j)! = (-1)^k (-k)_j / j!` for `j ≤ k`. -/
private theorem pochhammer_neg_nat_div_factorial_reflect {k j : ℕ} (hj : j ≤ k) :
    pochhammer (-(k : ℂ)) (k - j) / ((k - j).factorial : ℂ) =
      (-1) ^ k * (pochhammer (-(k : ℂ)) j / (j.factorial : ℂ)) := by
  have e1 : (((k - j).factorial : ℕ) : ℂ) * (k.descFactorial j : ℕ) = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  have e2 : ((j.factorial : ℕ) : ℂ) * (k.descFactorial (k - j) : ℕ) = k.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le k j)
    rw [Nat.sub_sub_self hj] at h
    exact_mod_cast h
  have f1 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pochhammer_neg_coe_nat, pochhammer_neg_coe_nat, mul_div_assoc', div_eq_div_iff f1 f2,
    neg_one_pow_sub_eq hj]
  linear_combination (-1 : ℂ) ^ k * (-1) ^ j * (e2 - e1)

/-- The well-poised ratio `(u)_j / (1 - k - u)_j` under `j ↦ k - j`. -/
private theorem pochhammer_ratio_reflect {k j : ℕ} (hj : j ≤ k) (u : ℂ)
    (hu : ∀ n : ℕ, -(k : ℂ) - u + 1 ≠ -n) :
    pochhammer u (k - j) / pochhammer (-(k : ℂ) - u + 1) (k - j) =
      (-1) ^ k * (pochhammer u j / pochhammer (-(k : ℂ) - u + 1) j) := by
  have p1 := pochhammer_ne_zero_of_not_neg_nat hu (k - j)
  have p2 := pochhammer_ne_zero_of_not_neg_nat hu j
  have h1 := pochhammer_one_sub_sub_mul (x := u) (m := k) hj
  have h2 := pochhammer_one_sub_sub_mul (x := u) (m := k) (Nat.sub_le k j)
  rw [Nat.sub_sub_self hj] at h2
  rw [show 1 - u - (k : ℂ) = -(k : ℂ) - u + 1 by ring] at h1 h2
  rw [neg_one_pow_sub_eq hj] at h1
  have hk2 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [mul_div_assoc', div_eq_div_iff p1 p2]
  linear_combination h2 - (-1) ^ k * h1 - (-1) ^ j * pochhammer u k * hk2

/-- `(x + 1)_j / (x)_j = (x + j) / x`. -/
private theorem pochhammer_add_one_div {x : ℂ} (hx : x ≠ 0) (hx' : ∀ n : ℕ, x ≠ -n) (j : ℕ) :
    pochhammer (x + 1) j / pochhammer x j = (x + j) / x := by
  have p := pochhammer_ne_zero_of_not_neg_nat hx' j
  have h1 := pochhammer_succ x j
  have h2 := pochhammer_succ_left x j
  rw [div_eq_div_iff p hx]
  linear_combination h1 - h2

/-- A terminating very-well-poised `₇F₆(1)` with `a = -k`, `k ≥ 1`, vanishes: its terms are
antisymmetric under `j ↦ k - j`. -/
private theorem veryWellPoised_sevenFSix_neg_nat (k : ℕ) (hk : k ≠ 0) (a b c d e f : ℂ)
    (ha : a = -k)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1}) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} 1 = 0 := by
  rw [generalizedHypergeometric_eq_finite hb (m := k) (by simp [ha]) 1]
  subst ha
  have hr (u : ℂ) (hu : -(k : ℂ) - u + 1 ∈ ({-(k : ℂ) / 2, -(k : ℂ) - b + 1, -(k : ℂ) - c + 1,
      -(k : ℂ) - d + 1, -(k : ℂ) - e + 1, -(k : ℂ) - f + 1} : Multiset ℂ)) (j : ℕ) (hj : j ≤ k) :=
    pochhammer_ratio_reflect hj u (hb _ hu)
  have hx : -(k : ℂ) / 2 ≠ 0 := by simpa using hk
  have hx' := hb (-(k : ℂ) / 2) (by simp)
  let r (u : ℂ) (j : ℕ) := pochhammer u j / pochhammer (-(k : ℂ) - u + 1) j
  let F (j : ℕ) := pochhammer (-(k : ℂ)) j / (j.factorial : ℂ) *
    ((-(k : ℂ) / 2 + j) / (-(k : ℂ) / 2)) * r b j * r c j * r d j * r e j * r f j
  have hF (j : ℕ) : generalizedHypergeometricCoeff {-(k : ℂ), -(k : ℂ) / 2 + 1, b, c, d, e, f}
      {-(k : ℂ) / 2, -(k : ℂ) - b + 1, -(k : ℂ) - c + 1, -(k : ℂ) - d + 1, -(k : ℂ) - e + 1,
        -(k : ℂ) - f + 1} j * 1 ^ j = F j := by
    simp only [F, r, ← pochhammer_add_one_div hx hx' j, generalizedHypergeometricCoeff,
      pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, one_pow, mul_one]
    ring
  have h6 : ((-1 : ℂ) ^ k) ^ 6 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrefl (j : ℕ) (hj : j ≤ k) : F (k - j) = -F j := by
    simp only [F, r]
    rw [pochhammer_neg_nat_div_factorial_reflect hj, hr b (by simp) j hj, hr c (by simp) j hj,
      hr d (by simp) j hj, hr e (by simp) j hj, hr f (by simp) j hj, Nat.cast_sub hj]
    linear_combination (-(pochhammer (-(k : ℂ)) j / (j.factorial : ℂ) *
      ((-(k : ℂ) / 2 + j) / (-(k : ℂ) / 2)) * r b j * r c j * r d j * r e j * r f j)) * h6
  unfold generalizedHypergeometricTruncated
  simp only [hF]
  have hS := Finset.sum_range_reflect F (k + 1)
  have hS' : ∑ j ∈ range (k + 1), F (k + 1 - 1 - j) = -∑ j ∈ range (k + 1), F j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.add_sub_cancel, hrefl j (by simpa [Nat.lt_succ_iff] using hj)]
  linear_combination (hS' - hS) / 2

/-- Whipple's transformation (16.4.15) when one of `d, e, f` is a nonpositive integer. -/
private theorem whipple_general_of_def (a b c d e f : ℂ)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1,
      a - f + 1, d + e + f - a})
    (hnum : LowerParametersRegular {a - d - e - f + 1})
    (hdef : ∃ m : ℕ, d = -m ∨ e = -m ∨ f = -m) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} 1 =
      Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - f + 1) *
      Gamma (a - d - e - f + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) *
        Gamma (a - d - f + 1) * Gamma (a - e - f + 1)) *
      generalizedHypergeometric {a - b - c + 1, d, e, f}
          {a - b + 1, a - c + 1, d + e + f - a} 1 := by
  obtain ⟨m, rfl | rfl | rfl⟩ := hdef
  · rw [show -(m : ℂ) + e + f - a = e + f + -(m : ℂ) - a by ring] at hb
    have h := whipple_general_of_neg_nat m a b c e f (fun x hx => hb x (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
      tauto)) (by
        rw [show a - e - f - -(m : ℂ) + 1 = a - -(m : ℂ) - e - f + 1 by ring]; exact hnum)
    have hU : ({a, a / 2 + 1, b, c, -(m : ℂ), e, f} : Multiset ℂ) =
        {a, a / 2 + 1, b, c, e, f, -(m : ℂ)} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    have hL : ({a / 2, a - b + 1, a - c + 1, a - -(m : ℂ) + 1, a - e + 1, a - f + 1} :
        Multiset ℂ) = {a / 2, a - b + 1, a - c + 1, a - e + 1, a - f + 1, a - -(m : ℂ) + 1} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    have hU4 : ({a - b - c + 1, -(m : ℂ), e, f} : Multiset ℂ) =
        {a - b - c + 1, e, f, -(m : ℂ)} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    rw [hU, hL, hU4, h, show a - -(m : ℂ) - e - f + 1 = a - e - f - -(m : ℂ) + 1 by ring,
      show a - -(m : ℂ) - e + 1 = a - e - -(m : ℂ) + 1 by ring,
      show a - -(m : ℂ) - f + 1 = a - f - -(m : ℂ) + 1 by ring,
      show -(m : ℂ) + e + f - a = e + f + -(m : ℂ) - a by ring]
    ring
  · rw [show d + -(m : ℂ) + f - a = d + f + -(m : ℂ) - a by ring] at hb
    have h := whipple_general_of_neg_nat m a b c d f (fun x hx => hb x (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
      tauto)) (by
        rw [show a - d - f - -(m : ℂ) + 1 = a - d - -(m : ℂ) - f + 1 by ring]; exact hnum)
    have hU : ({a, a / 2 + 1, b, c, d, -(m : ℂ), f} : Multiset ℂ) =
        {a, a / 2 + 1, b, c, d, f, -(m : ℂ)} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    have hL : ({a / 2, a - b + 1, a - c + 1, a - d + 1, a - -(m : ℂ) + 1, a - f + 1} :
        Multiset ℂ) = {a / 2, a - b + 1, a - c + 1, a - d + 1, a - f + 1, a - -(m : ℂ) + 1} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    have hU4 : ({a - b - c + 1, d, -(m : ℂ), f} : Multiset ℂ) =
        {a - b - c + 1, d, f, -(m : ℂ)} := by
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
    rw [hU, hL, hU4, h, show a - d - -(m : ℂ) - f + 1 = a - d - f - -(m : ℂ) + 1 by ring,
      show a - -(m : ℂ) - f + 1 = a - f - -(m : ℂ) + 1 by ring,
      show d + -(m : ℂ) + f - a = d + f + -(m : ℂ) - a by ring]
    ring
  · exact whipple_general_of_neg_nat m a b c d e hb hnum


/-- Whipple transformation wherever the printed Gamma numerator is defined, including
all terminating upper choices. Removable Gamma-pole cases with d,e,f terminating
are covered by the proved finite Pochhammer form `whipple_7F6` and symmetry. -/
@[dlmf 16.4.E15]
theorem generalizedHypergeometric_whipple_general (a b c d e f : ℂ)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1,
      a - f + 1, d + e + f - a})
    (hnum : LowerParametersRegular {a - d - e - f + 1})
    (hterm : IsTerminating {a - b - c + 1, d, e, f})
    (hconv : 0 < (2 * a + 2 - b - c - d - e - f).re ∨
      IsTerminating {a, b, c, d, e, f}) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d, e, f}
      {a / 2, a - b + 1, a - c + 1, a - d + 1, a - e + 1, a - f + 1} 1 =
      Gamma (a - d + 1) * Gamma (a - e + 1) * Gamma (a - f + 1) *
      Gamma (a - d - e - f + 1) /
      (Gamma (a + 1) * Gamma (a - d - e + 1) *
        Gamma (a - d - f + 1) * Gamma (a - e - f + 1)) *
      generalizedHypergeometric {a - b - c + 1, d, e, f}
          {a - b + 1, a - c + 1, d + e + f - a} 1 := by
  by_cases hdef : ∃ m : ℕ, d = -m ∨ e = -m ∨ f = -m
  · exact whipple_general_of_def a b c d e f hb hnum hdef
  obtain ⟨x, hx, n, rfl⟩ := hterm
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  have hn : a - b - c + 1 = -n := by
    rcases hx with hx | hx | hx | hx
    · exact hx.symm
    · exact (hdef ⟨n, Or.inl hx.symm⟩).elim
    · exact (hdef ⟨n, Or.inr (Or.inl hx.symm)⟩).elim
    · exact (hdef ⟨n, Or.inr (Or.inr hx.symm)⟩).elim
  rcases hconv with hconv | ⟨y, hy, k, rfl⟩
  · have hreg3 : LowerParametersRegular {a - b + 1, a - c + 1, d + e + f - a} := fun x hx =>
      hb x (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
        tauto)
    rw [generalizedHypergeometric_whipple_nonterminating_left n a b c d e f hn hb hconv,
      generalizedHypergeometric_eq_finite hreg3 (m := n) (by simp [hn]) 1]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
  rcases hy with hy | hy | hy | hy | hy | hy
  · have hk : k ≠ 0 := by
      rintro rfl
      exact hb (a / 2) (by simp) 0 (by rw [← hy]; simp)
    have hG : Gamma (a + 1) = 0 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [← hy, show -((k' + 1 : ℕ) : ℂ) + 1 = -k' by push_cast; ring]
      exact Complex.Gamma_neg_nat_eq_zero k'
    rw [veryWellPoised_sevenFSix_neg_nat k hk a b c d e f hy.symm (fun x hx => hb x (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
      tauto)), hG]
    simp
  · exact (hb (a - c + 1) (by simp) (n + k) (by push_cast; linear_combination hn - hy)).elim
  · exact (hb (a - b + 1) (by simp) (n + k) (by push_cast; linear_combination hn - hy)).elim
  · exact (hdef ⟨k, Or.inl hy.symm⟩).elim
  · exact (hdef ⟨k, Or.inr (Or.inl hy.symm)⟩).elim
  · exact (hdef ⟨k, Or.inr (Or.inr hy.symm)⟩).elim

/-- The Thomae expression supplies parameter continuation beyond the original unit
series region; at Gamma poles its totalized value is not an assigned finite limit. -/
@[expose,
  dlmf 16.4.E11]
def gen3F2UnitThomae (a b c d e : ℂ) : ℂ :=
  Gamma e * Gamma (d + e - a - b - c) /
    (Gamma (e - a) * Gamma (d + e - b - c)) *
    generalizedHypergeometric {a, d - b, d - c} {d, d + e - b - c} 1

/-- Joint analyticity in the convergent unit-series parameter region (16.4, prose). -/
private lemma analyticOnNhd_generalizedHypergeometric_three_two_one_params :
    AnalyticOnNhd ℂ (fun P : Fin 5 → ℂ => generalizedHypergeometric {P 0, P 1, P 2} {P 3, P 4} 1)
      {P | LowerParametersRegular {P 3, P 4} ∧ 0 < (P 3 + P 4 - P 0 - P 1 - P 2).re} := by
  simpa only [UnitParameterSeries.convergenceRegion_def] using
    UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one

/-- The continued expression is jointly analytic at its regular parameter points in
the full printed e−a half-space, including points outside original series convergence. -/
@[dlmf 16.4.E11]
theorem analyticOnNhd_gen3F2UnitThomae_params :
    AnalyticOnNhd ℂ (fun P : Fin 5 → ℂ => gen3F2UnitThomae (P 0) (P 1) (P 2) (P 3) (P 4))
      {P | LowerParametersRegular {P 3, P 4, P 3 + P 4 - P 1 - P 2,
        P 3 + P 4 - P 0 - P 1 - P 2} ∧ 0 < (P 4 - P 0).re} := by
  intro P hP
  have hΓ : AnalyticOnNhd ℂ Gamma {z : ℂ | ∀ n : ℕ, z ≠ -(n:ℂ)} := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_not_neg_nat
    intro z hz
    exact (differentiableAt_Gamma z hz).differentiableWithinAt
  have he : ∀ n : ℕ, P 4 ≠ -(n:ℂ) := hP.1 _ (by simp)
  have hs : ∀ n : ℕ, P 3+P 4-P 0-P 1-P 2 ≠ -(n:ℂ) := hP.1 _ (by simp)
  have hD : ∀ n : ℕ, P 3+P 4-P 1-P 2 ≠ -(n:ℂ) := hP.1 _ (by simp)
  have hea : ∀ n : ℕ, P 4-P 0 ≠ -(n:ℂ) := Complex.ne_neg_natCast_of_re_pos hP.2
  have hproj (i : Fin 5) : AnalyticAt ℂ (fun Q : Fin 5 → ℂ => Q i) P :=
    (ContinuousLinearMap.proj i : (Fin 5 → ℂ) →L[ℂ] ℂ).analyticAt P
  let T (Q : Fin 5 → ℂ) : Fin 5 → ℂ :=
    ![Q 0,Q 3-Q 1,Q 3-Q 2,Q 3,Q 3+Q 4-Q 1-Q 2]
  have hT : AnalyticAt ℂ T P := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact hproj 0
    · exact (hproj 3).sub (hproj 1)
    · exact (hproj 3).sub (hproj 2)
    · exact hproj 3
    · exact (((hproj 3).add (hproj 4)).sub (hproj 1)).sub (hproj 2)
  have hTr : T P ∈ UnitParameterSeries.convergenceRegion := by
    rw [UnitParameterSeries.convergenceRegion_def]
    constructor
    · intro u hu n
      dsimp only [T] at hu
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact hP.1 _ (by simp) n
      · exact hD n
    · have he := hP.2
      dsimp [T]
      simp only [sub_re] at he ⊢
      linarith
  have hF := (UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hTr).comp hT
  have hRatio := (((hΓ _ he).comp (x := P) (hproj 4)).mul
    ((hΓ _ hs).comp (x := P)
      (((((hproj 3).add (hproj 4)).sub (hproj 0)).sub (hproj 1)).sub (hproj 2)))).div
    (((hΓ _ hea).comp (x := P) ((hproj 4).sub (hproj 0))).mul
      ((hΓ _ hD).comp (x := P) ((((hproj 3).add (hproj 4)).sub (hproj 1)).sub (hproj 2))))
    (mul_ne_zero (Gamma_ne_zero hea) (Gamma_ne_zero hD))
  exact hRatio.mul hF

end DLMF.Hypergeometric
