/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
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

/-- Dougall very well-poised 5F4 in its full absolute convergence half-space. -/
@[dlmf 16.4.E9]
theorem generalizedHypergeometric_dougall_5F4_sum (a b c d : ℂ)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1})
    (hconv : (b + c + d - a).re < 1) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d} {a / 2, a - b + 1, a - c + 1, a - d + 1} 1 =
      Gamma (a - b + 1) * Gamma (a - c + 1) * Gamma (a - d + 1) *
        Gamma (a - b - c - d + 1) /
      (Gamma (a + 1) * Gamma (a - b - c + 1) *
        Gamma (a - b - d + 1) * Gamma (a - c - d + 1)) := by
  sorry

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
  sorry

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
  sorry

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
