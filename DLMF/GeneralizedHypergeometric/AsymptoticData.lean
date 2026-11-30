/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialEquations
import DLMFMathlib.Analysis.Complex.BarnesResidue
public import TauCeti.Analysis.Contour.Residue.Basic
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
import Mathlib.LinearAlgebra.Lagrange
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Coefficients for the asymptotic expansions of `ₚF_q`

The constants and coefficients of the asymptotic expansions of DLMF §16.11.

## Main definitions

* `generalizedAsymptoticKappa`, `generalizedAsymptoticNu`: the exponential index `κ` and exponent
  `ν`, DLMF 16.11.3.
* `generalizedAsymptoticCRaw`, `generalizedAsymptoticC`, `generalizedAsymptoticEkm`: the
  coefficients of the exponential expansion, DLMF 16.11.4–16.11.5.
* `generalizedETermLog`, `generalizedHTermLog`: the formal exponential and algebraic series, DLMF
  16.11.1–16.11.2.
* `generalizedHResidueLog`, `generalizedHTruncLog`: algebraic terms at arbitrary (possibly multiple)
  poles.

## Main results

* `generalizedAsymptoticC_recurrence`, `generalizedAsymptoticC_limit`: the coefficient recurrence
  and its continuation to repeated lower parameters (`generalizedAsymptoticC_limit'` for all `p`,
  `q`).

-/

public section
open Complex Filter Set Finset
open scoped Topology Real
noncomputable section
namespace DLMF.Hypergeometric

/-- The positive exponential index kappa, for p<q+1 (16.11.3). -/
@[expose,
  dlmf 16.11.E3]
def generalizedAsymptoticKappa (p q : ℕ) : ℕ := q + 1 - p

/-- The full complex exponent nu (16.11.3). -/
@[expose,
  dlmf 16.11.E3]
def generalizedAsymptoticNu {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) : ℂ :=
  (∑ j, a j) - (∑ j, b j) + ((q : ℂ) - p) / 2

/-- Append the fixed lower parameter b_(q+1)=1 used by the coefficient recurrence. -/
@[expose]
def generalizedAsymptoticAugment {q : ℕ} (b : Fin q → ℂ) (j : Fin (q + 1)) : ℂ :=
  if hj : j.val < q then b ⟨j.val, hj⟩ else 1

/-- The raw e_(k,m) coefficient, where the augmented lower parameters are distinct. -/
@[expose,
  dlmf 16.11.E5]
def generalizedAsymptoticEkm {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (k m : ℕ) : ℂ :=
  ∑ j : Fin (q + 1),
    pochhammer (1 - generalizedAsymptoticNu a b - generalizedAsymptoticKappa p q *
        generalizedAsymptoticAugment b j + m)
      (generalizedAsymptoticKappa p q + k - m) *
    (∏ i, (a i - generalizedAsymptoticAugment b j)) /
      (∏ i ∈ univ.erase j, (generalizedAsymptoticAugment b i - generalizedAsymptoticAugment b j))

/-- Raw c coefficients from the complete finite recurrence (16.11.4). -/
@[expose,
  dlmf 16.11.E4]
def generalizedAsymptoticCRaw {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => -(∑ m : Fin (k + 1), generalizedAsymptoticCRaw a b m.val *
      generalizedAsymptoticEkm a b (k + 1) m.val) /
      ((k + 1 : ℂ) * (generalizedAsymptoticKappa p q : ℂ) ^ generalizedAsymptoticKappa p q)
termination_by k => k

/-- Distinct generic perturbation of the lower parameters, keeping the appended one fixed. -/
@[expose]
def generalizedAsymptoticPerturb {q : ℕ} (b : Fin q → ℂ) (ε : ℂ) (j : Fin q) : ℂ :=
  b j + (j.val + 1) * ε

/-- The coefficient c_k with removable repeated-parameter cases retained by continuation. -/
@[expose]
def generalizedAsymptoticC {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (k : ℕ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun ε => generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b ε)
      k)

/-- The kth formal exponential term E_(p,q) on the logarithm sheet w (16.11.1). -/
@[expose,
  dlmf 16.11.E1]
def generalizedETermLog {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ) (k : ℕ) : ℂ :=
  let κ := (generalizedAsymptoticKappa p q : ℂ)
  let ν := generalizedAsymptoticNu a b
  (2 * Real.pi : ℂ) ^ (((p : ℂ) - q) / 2) * κ ^ (-ν - 1 / 2) *
    Complex.exp (κ * Complex.exp (w / κ)) * generalizedAsymptoticC a b k *
    Complex.exp ((ν - k) * (Complex.log κ + w / κ))

/-- The formal algebraic simple-pole term H_(p,q) on logarithm sheet w (16.11.2). -/
@[expose,
  dlmf 16.11.E2]
def generalizedHTermLog {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (w : ℂ) (jk : Fin p × ℕ) : ℂ :=
  (-1 : ℂ) ^ jk.2 / jk.2.factorial * Gamma (a jk.1 + jk.2) *
    (∏ i ∈ univ.erase jk.1, Gamma (a i - a jk.1 - jk.2)) /
    gammaProduct (shiftParameters (parametersOfFin b) (-a jk.1 - jk.2)) *
    Complex.exp ((-a jk.1 - jk.2) * w)

/-- The distinct upper-pole set, which does not count resonant coincidences twice. -/
@[expose]
def generalizedHPoleSet {p : ℕ} (a : Fin p → ℂ) : Set ℂ :=
  {s | ∃ j : Fin p, ∃ k : ℕ, s = -a j - k}

/-- The algebraic formal term at any pole, including logarithmic multiple-pole terms. -/
@[expose]
def generalizedHResidueLog {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (w s : ℂ) : ℂ :=
  TauCeti.Contour.residue (barnesKernelLog (parametersOfFin a) (parametersOfFin b) w) s

/-- A finite set of distinct algebraic poles through order N. -/
@[expose]
def generalizedHPoleTrunc {p : ℕ} (a : Fin p → ℂ) (N : ℕ) : Finset ℂ := by
  classical
  exact ((Finset.univ : Finset (Fin p)).product (Finset.range N)).image
      (fun jk : Fin p × ℕ => -a jk.1 - jk.2)

/-- The finite algebraic expansion, retaining full residues at resonant poles. -/
@[expose]
def generalizedHTruncLog {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ) (N : ℕ) : ℂ :=
  ∑ s ∈ generalizedHPoleTrunc a N, generalizedHResidueLog a b w s

/-- The exponential remainder scale, with its branch fixed by w. -/
@[expose]
def generalizedEScaleLog {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ) (N : ℕ) : ℂ :=
  let κ := (generalizedAsymptoticKappa p q : ℂ)
  Complex.exp (κ * Complex.exp (w / κ)) *
    Complex.exp ((generalizedAsymptoticNu a b - N) * (Complex.log κ + w / κ))

/-- An algebraic remainder bound, with sufficient logarithmic degree for repeated poles. -/
@[expose]
def generalizedHScaleLog {p : ℕ} (a : Fin p → ℂ) (w : ℂ) (N : ℕ) : ℝ :=
  (1 + ‖w‖) ^ (p - 1) * ∑ j, ‖Complex.exp ((-a j - N) * w)‖

/-- Approach to infinity in a closed half of the full principal logarithm sector. -/
@[expose]
def generalizedInfinityLogHalf (ε : ℝ) : Filter ℂ :=
  comap Complex.re atTop ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi ∧ 0 ≤ ε * w.im}

/-- The selected large-parameter shift for16.11.10. -/
@[expose]
def generalizedPartialShift {n : ℕ} (a : Fin n → ℂ) (k : ℕ) (r : ℝ) (j : Fin n) : ℂ :=
  if j.val < k then a j + r else a j

/-- Each augmented lower parameter varies continuously with the parameter vector. -/
private lemma generalizedAsymptoticAugment_continuous {q : ℕ} (j : Fin (q + 1)) :
    Continuous (fun b : Fin q → ℂ => generalizedAsymptoticAugment b j) := by
  unfold generalizedAsymptoticAugment
  split_ifs <;> fun_prop

/-- The exponential exponent is continuous in the lower parameters. -/
private lemma generalizedAsymptoticNu_continuous {p q : ℕ} (a : Fin p → ℂ) :
    Continuous (fun b : Fin q → ℂ => generalizedAsymptoticNu a b) := by
  unfold generalizedAsymptoticNu
  fun_prop

/-- The finite coefficient sum is continuous where the augmented lower parameters are distinct. -/
lemma generalizedAsymptoticEkm_continuousAt {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : Function.Injective (generalizedAsymptoticAugment b)) (k m : ℕ) :
    ContinuousAt (fun c : Fin q → ℂ => generalizedAsymptoticEkm a c k m) b := by
  classical
  unfold generalizedAsymptoticEkm
  apply tendsto_finsetSum
  intro j hj
  apply ContinuousAt.div
  · apply ContinuousAt.mul
    · exact (ascPochhammer ℂ _).continuous.continuousAt.comp (by
        exact (((continuous_const.sub (generalizedAsymptoticNu_continuous a)).sub
          (continuous_const.mul (generalizedAsymptoticAugment_continuous j))).add
              continuous_const).continuousAt)
    · apply tendsto_finsetProd
      intro i hi
      exact (continuous_const.sub (generalizedAsymptoticAugment_continuous j)).continuousAt
  · apply tendsto_finsetProd
    intro i hi
    exact ((generalizedAsymptoticAugment_continuous i).sub (generalizedAsymptoticAugment_continuous
        j)).continuousAt
  · exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hi).1 (hb he))

/-- The raw finite recurrence is continuous at distinct augmented lower parameters. -/
lemma generalizedAsymptoticCRaw_continuousAt {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : Function.Injective (generalizedAsymptoticAugment b)) (k : ℕ) :
    ContinuousAt (fun c : Fin q → ℂ => generalizedAsymptoticCRaw a c k) b := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa [generalizedAsymptoticCRaw] using (continuousAt_const :
        ContinuousAt (fun _ : Fin q → ℂ => (1 : ℂ)) b)
    | succ k =>
      simp only [generalizedAsymptoticCRaw]
      apply ContinuousAt.div_const
      apply ContinuousAt.neg
      apply tendsto_finsetSum
      intro m hm
      exact (ih m m.isLt).mul (generalizedAsymptoticEkm_continuousAt a b hb (k + 1) m)

/-- At distinct augmented lower parameters, the selected limiting coefficient equals
the ordinary finite recurrence coefficient. -/
lemma generalizedAsymptoticC_eq_raw {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : Function.Injective (generalizedAsymptoticAugment b)) (k : ℕ) :
    generalizedAsymptoticC a b k = generalizedAsymptoticCRaw a b k := by
  have he : generalizedAsymptoticPerturb b 0 = b := by ext j; simp [generalizedAsymptoticPerturb]
  have hc := (generalizedAsymptoticCRaw_continuousAt a b hb k).comp_of_eq (show ContinuousAt
    (fun ε : ℂ => generalizedAsymptoticPerturb b ε) 0 by
      unfold generalizedAsymptoticPerturb
      fun_prop) he
  simpa only [generalizedAsymptoticC, Function.comp_def, he] using
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).limUnder_eq

/-- The complete printed recurrence on its nonsingular augmented-parameter domain. -/
@[dlmf 16.11.E4]
theorem generalizedAsymptoticC_recurrence {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : Function.Injective (generalizedAsymptoticAugment b)) :
    generalizedAsymptoticC a b 0 = 1 ∧ ∀ k : ℕ, generalizedAsymptoticC a b (k + 1) =
      -(∑ m ∈ range (k + 1), generalizedAsymptoticC a b m * generalizedAsymptoticEkm a b (k + 1)
          m) /
        ((k + 1 : ℂ) * (generalizedAsymptoticKappa p q : ℂ) ^ generalizedAsymptoticKappa p q) := by
  constructor
  · rw [generalizedAsymptoticC_eq_raw a b hb, generalizedAsymptoticCRaw]
  · intro k
    simp only [generalizedAsymptoticC_eq_raw a b hb, generalizedAsymptoticCRaw]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun m => generalizedAsymptoticCRaw a b m *
      generalizedAsymptoticEkm a b (k + 1) m) (k + 1)

/-! ### Continuation of the coefficients through repeated lower parameters -/

namespace DividedDifference

open Polynomial

/-- Products over the complement of a point as products over `succAbove`. -/
private lemma prod_erase_eq_prod_succAbove {m : ℕ} (f : Fin (m + 1) → ℂ) (j : Fin (m + 1)) :
    ∏ i ∈ univ.erase j, f i = ∏ i : Fin m, f (j.succAbove i) := by
  classical
  have h := Fin.prod_univ_succAbove (fun i => if i = j then 1 else f i) j
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)] at h
  simp only [↓reduceIte, one_mul] at h
  rw [show ∏ i ∈ univ.erase j, f i = ∏ i ∈ univ.erase j, (if i = j then 1 else f i) from
    prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi], h]
  exact prod_congr rfl fun i _ => by simp [Fin.succAbove_ne j i]

/-- Splitting off the node `0` from a product over the complement of `k.succ`. -/
private lemma prod_erase_succ {m : ℕ} (f : Fin (m + 1) → ℂ) (k : Fin m) :
    ∏ i ∈ univ.erase k.succ, f i = f 0 * ∏ i ∈ univ.erase k, f i.succ := by
  cases m with
  | zero => exact k.elim0
  | succ m =>
    rw [prod_erase_eq_prod_succAbove, prod_erase_eq_prod_succAbove, Fin.prod_univ_succ,
      Fin.succ_succAbove_zero]
    simp only [Fin.succ_succAbove_succ]

/-- The divided-difference sum of the monomial `X ^ d` at the nodes `x`. -/
private noncomputable def monomialSum {n : ℕ} (d : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ j, x j ^ d / ∏ i ∈ univ.erase j, (x j - x i)

/-- Adding one coefficient gives the recurrence for the finite monomial sum. -/
private lemma monomialSum_succ {m : ℕ} (d : ℕ) (x : Fin (m + 1) → ℂ) (hx : Function.Injective x) :
    monomialSum (d + 1) x = monomialSum d (Fin.tail x) + x 0 * monomialSum d x := by
  have hsplit : monomialSum (d + 1) x =
      ∑ j, x j ^ d * (x j - x 0) / ∏ i ∈ univ.erase j, (x j - x i) + x 0 * monomialSum d x := by
    rw [monomialSum, monomialSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, Fin.sum_univ_succ, sub_self, mul_zero, zero_div, zero_add]
  congr 1
  rw [monomialSum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_erase_succ (fun i => x k.succ - x i)]
  have hne : x k.succ - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero k))
  simp only [Fin.tail]
  field_simp

/-- The finite monomial sum extends continuously with its prescribed parameter values. -/
private lemma exists_continuous_monomialSum (n d : ℕ) :
    ∃ Q : (Fin n → ℂ) → ℂ, Continuous Q ∧
      ∀ x, Function.Injective x → monomialSum d x = Q x := by
  induction n generalizing d with
  | zero => exact ⟨fun _ => 0, continuous_const, fun x _ => by simp [monomialSum]⟩
  | succ m ihm =>
    induction d with
    | zero =>
      refine ⟨fun _ => (1 : Polynomial ℂ).coeff m, continuous_const, fun x hx => ?_⟩
      have h := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin (m + 1)))) (v := x)
        hx.injOn (P := 1) (by simp; positivity)
      simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel, Polynomial.eval_one] at h
      rw [h, monomialSum]
      simp
    | succ d ihd =>
      obtain ⟨Q₁, hQ₁, hQ₁e⟩ := ihm d
      obtain ⟨Q₂, hQ₂, hQ₂e⟩ := ihd
      refine ⟨fun x => Q₁ (Fin.tail x) + x 0 * Q₂ x, ?_, fun x hx => ?_⟩
      · have ht : Continuous (fun x : Fin (m + 1) → ℂ => Fin.tail x) := by
          unfold Fin.tail; fun_prop
        exact (hQ₁.comp ht).add ((continuous_apply 0).mul hQ₂)
      · rw [monomialSum_succ d x hx, hQ₁e (Fin.tail x) (hx.comp (Fin.succ_injective m)), hQ₂e x hx]

/-- The divided-difference sum of a polynomial as a combination of monomial sums. -/
private lemma sum_eval_div_eq {n N : ℕ} (P : Polynomial ℂ) (hP : P.natDegree < N) (x : Fin n → ℂ) :
    ∑ j, P.eval (x j) / ∏ i ∈ univ.erase j, (x j - x i) =
      ∑ d ∈ Finset.range N, P.coeff d * monomialSum d x := by
  simp_rw [monomialSum, mul_sum, Polynomial.eval_eq_sum_range' hP, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  ring

/-- Coefficients of a family of polynomials of bounded degree depending continuously on a
parameter at every point are continuous in the parameter. -/
private lemma continuous_coeff {N : ℕ} (P : ℂ → Polynomial ℂ) (hP : ∀ ε, (P ε).natDegree < N)
    (hc : ∀ t, Continuous fun ε => (P ε).eval t) (d : ℕ) :
    Continuous fun ε => (P ε).coeff d := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range N) :=
    fun i _ j _ h => by simpa using h
  have he : ∀ ε, (P ε).coeff d = ∑ i ∈ Finset.range N,
      (P ε).eval (i : ℂ) * (Lagrange.basis (Finset.range N) (fun i : ℕ => (i : ℂ)) i).coeff d := by
    intro ε
    have hdeg : (P ε).degree < (Finset.range N).card := by
      rw [card_range]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hP ε)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hc _).mul continuous_const

/-- Divided-difference sums of continuously varying polynomials at continuously varying nodes
agree, at distinct nodes, with a continuous function. -/
private lemma exists_continuous_sum_eval_div {n N : ℕ} (P : ℂ → Polynomial ℂ)
    (hP : ∀ ε, (P ε).natDegree < N) (hc : ∀ t, Continuous fun ε => (P ε).eval t)
    (x : ℂ → Fin n → ℂ) (hx : Continuous x) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ ε, Function.Injective (x ε) →
      ∑ j, (P ε).eval (x ε j) / ∏ i ∈ univ.erase j, (x ε j - x ε i) = G ε := by
  choose Q hQ hQe using fun d => exists_continuous_monomialSum n d
  refine ⟨fun ε => ∑ d ∈ Finset.range N, (P ε).coeff d * Q d (x ε), ?_, fun ε hε => ?_⟩
  · exact continuous_finsetSum _ fun d _ =>
      (continuous_coeff P hP hc d).mul ((hQ d).comp hx)
  · rw [sum_eval_div_eq (P ε) (hP ε)]
    exact sum_congr rfl fun d _ => by rw [hQe d _ hε]

end DividedDifference

namespace CoefficientLimit

open Polynomial DividedDifference

/-- An affine perturbation of a nonzero parameter remains nonzero near the base point. -/
private lemma eventually_affine_ne_zero (α β : ℂ) (hβ : β ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), α + β * ε ≠ 0 := by
  by_cases hα : α = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [hα] using mul_ne_zero hβ hε
  · have ht : Tendsto (fun ε : ℂ => α + β * ε) (𝓝 0) (𝓝 α) := by
      have hc : Continuous (fun ε : ℂ => α + β * ε) := by fun_prop
      have h0 := hc.tendsto 0
      rwa [mul_zero, add_zero] at h0
    exact (ht.eventually_ne hα).filter_mono nhdsWithin_le_nhds

/-- Slopes of the perturbed augmented parameters. -/
private def augmentSlope (q : ℕ) (j : Fin (q + 1)) : ℂ := if j.val < q then (j.val + 1 : ℂ) else 0

/-- The augmented parameter list agrees with its explicitly perturbed form. -/
private lemma augment_perturb {q : ℕ} (b : Fin q → ℂ) (ε : ℂ) (j : Fin (q + 1)) :
    generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) j =
      generalizedAsymptoticAugment b j + augmentSlope q j * ε := by
  unfold generalizedAsymptoticAugment augmentSlope generalizedAsymptoticPerturb
  split_ifs <;> simp

/-- Distinct augmentation slopes give distinct parameters. -/
private lemma augmentSlope_injective (q : ℕ) : Function.Injective (augmentSlope q) := by
  intro i j h
  unfold augmentSlope at h
  apply Fin.ext
  split_ifs at h with hi hj hj
  · have : ((i.val : ℕ) : ℂ) = (j.val : ℕ) := by linear_combination h
    exact_mod_cast this
  · exact absurd h (by norm_cast)
  · exact absurd h.symm (by norm_cast)
  · omega

/-- The augmented parameter family is injective for sufficiently small perturbations. -/
private lemma eventually_injective_augment {q : ℕ} (b : Fin q → ℂ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      Function.Injective (generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε)) := by
  have h : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ ij : Fin (q + 1) × Fin (q + 1), ij.1 ≠ ij.2 →
      generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) ij.1 ≠
        generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) ij.2 := by
    rw [eventually_all]
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [eventually_affine_ne_zero
        (generalizedAsymptoticAugment b i - generalizedAsymptoticAugment b j)
        (augmentSlope q i - augmentSlope q j)
        (sub_ne_zero.mpr ((augmentSlope_injective q).ne hij))] with ε hε _
      rw [augment_perturb, augment_perturb]
      intro he
      apply hε
      linear_combination he
  filter_upwards [h] with ε hε i j he
  by_contra hne
  exact hε (i, j) hne he

/-- The augmented perturbation depends continuously on the parameter. -/
private lemma continuous_augment_perturb {q : ℕ} (b : Fin q → ℂ) :
    Continuous fun ε : ℂ => generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) := by
  refine continuous_pi fun j => ?_
  simp_rw [augment_perturb]
  fun_prop

/-- The perturbed exponent depends continuously on the parameter. -/
private lemma continuous_nu_perturb {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    Continuous fun ε : ℂ => generalizedAsymptoticNu a (generalizedAsymptoticPerturb b ε) := by
  unfold generalizedAsymptoticNu generalizedAsymptoticPerturb
  fun_prop

/-- The coefficient family admits the stated continuous parameter extension. -/
private lemma exists_continuous_ekm {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (k m : ℕ) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ ε,
      Function.Injective (generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε)) →
        generalizedAsymptoticEkm a (generalizedAsymptoticPerturb b ε) k m = G ε := by
  set M := generalizedAsymptoticKappa p q + k - m
  set κ : ℂ := (generalizedAsymptoticKappa p q : ℂ)
  set ν := fun ε : ℂ => generalizedAsymptoticNu a (generalizedAsymptoticPerturb b ε)
  let P : ℂ → Polynomial ℂ := fun ε => C ((-1 : ℂ) ^ q) *
    (ascPochhammer ℂ M).comp (C (1 - ν ε + m) - C κ * X) * ∏ i, (C (a i) - X)
  have hdeg : ∀ ε, (P ε).natDegree < M + p + 1 := by
    intro ε
    refine Nat.lt_succ_of_le ?_
    refine (natDegree_mul_le).trans (add_le_add ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
      rw [ascPochhammer_natDegree]
      have h1 : (C (1 - ν ε + m) - C κ * X).natDegree ≤ 1 := by compute_degree
      nlinarith
    · refine (Polynomial.natDegree_prod_le (s := univ) (f := fun i => C (a i) - X)).trans ?_
      have h2 : ∀ i, (C (a i) - X).natDegree ≤ 1 := fun i => by compute_degree
      calc ∑ i, (C (a i) - X).natDegree ≤ ∑ _i : Fin p, 1 :=
            Finset.sum_le_sum (f := fun i => (C (a i) - X).natDegree) (g := fun _ => 1)
              fun i _ => h2 i
        _ = p := by simp
  have heval : ∀ ε t, (P ε).eval t =
      (-1 : ℂ) ^ q * pochhammer (1 - ν ε - κ * t + m) M * ∏ i, (a i - t) := by
    intro ε t
    simp only [P, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_prod, pochhammer]
    congr 3
    ring
  have hc : ∀ t, Continuous fun ε => (P ε).eval t := by
    intro t
    simp_rw [heval]
    have := continuous_nu_perturb a b
    exact (continuous_const.mul ((ascPochhammer ℂ M).continuous.comp
      (((continuous_const.sub this).sub continuous_const).add continuous_const))).mul
        continuous_const
  obtain ⟨G, hG, hGe⟩ := exists_continuous_sum_eval_div P hdeg hc _
    (continuous_augment_perturb b)
  refine ⟨G, hG, fun ε hε => ?_⟩
  rw [← hGe ε hε, generalizedAsymptoticEkm]
  refine sum_congr rfl fun j _ => ?_
  rw [heval]
  have hprod : ∏ i ∈ univ.erase j, (generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε)
      i -
      generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) j) = (-1 : ℂ) ^ q *
      ∏ i ∈ univ.erase j, (generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) j -
        generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) i) := by
    rw [show (-1 : ℂ) ^ q = ∏ _i ∈ univ.erase j, (-1 : ℂ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [hprod]
  have hs : ((-1 : ℂ) ^ q) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  have hne : ∏ i ∈ univ.erase j, (generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) j
      -
        generalizedAsymptoticAugment (generalizedAsymptoticPerturb b ε) i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (fun he => (mem_erase.mp hi).1 (hε he).symm)
  have h1 : ((-1 : ℂ) ^ q) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  rw [hs, mul_one, mul_comm]
  congr 2
  simp only [ν, κ]
  ring

/-- The unnormalized asymptotic coefficient admits a continuous parameter extension. -/
private lemma exists_continuous_cRaw {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (k : ℕ) :
    ∃ G : ℂ → ℂ, Continuous G ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b
          ε) k = G ε := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact ⟨fun _ => 1, continuous_const, Eventually.of_forall fun ε => by
        simp [generalizedAsymptoticCRaw]⟩
    | succ k =>
      choose C hC hCe using fun m : Fin (k + 1) => ih m.val (by omega)
      choose E hE hEe using fun m : Fin (k + 1) => exists_continuous_ekm a b (k + 1) m.val
      refine ⟨fun ε => -(∑ m : Fin (k + 1), C m ε * E m ε) /
        ((k + 1 : ℂ) * (generalizedAsymptoticKappa p q : ℂ) ^ generalizedAsymptoticKappa p
            q), ?_, ?_⟩
      · exact ((continuous_finsetSum _ fun m _ => (hC m).mul (hE m)).neg).div_const _
      · have hall : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ m : Fin (k + 1),
            generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b ε) m.val = C m ε :=
          eventually_all.mpr hCe
        filter_upwards [hall, eventually_injective_augment b] with ε hε hinj
        rw [generalizedAsymptoticCRaw]
        congr 2
        exact sum_congr rfl fun m _ => by rw [hε m, hEe m ε hinj]

end CoefficientLimit

/-- All repeated lower-parameter cases have the finite limiting coefficient, for all `p` and `q`.
Stronger than DLMF, which assumes `p < q + 1`. -/
@[dlmf 16.11.E4, dlmf 16.11.E5]
theorem generalizedAsymptoticC_limit' {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (k : ℕ) :
    Tendsto (fun ε : ℂ => generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b ε) k)
      (𝓝[≠] 0) (𝓝 (generalizedAsymptoticC a b k)) := by
  obtain ⟨G, hG, hGe⟩ := CoefficientLimit.exists_continuous_cRaw a b k
  have ht : Tendsto (fun ε : ℂ => generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b ε) k)
      (𝓝[≠] 0) (𝓝 (G 0)) :=
    ((hG.tendsto 0).mono_left nhdsWithin_le_nhds).congr' (hGe.mono fun ε h => h.symm)
  rwa [generalizedAsymptoticC, ht.limUnder_eq]

/-- All repeated lower-parameter cases have the finite limiting coefficient. -/
@[dlmf 16.11.E4, dlmf 16.11.E5]
theorem generalizedAsymptoticC_limit {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (_hpq : p < q + 1)
    (k : ℕ) :
    Tendsto (fun ε : ℂ => generalizedAsymptoticCRaw a (generalizedAsymptoticPerturb b ε) k)
      (𝓝[≠] 0) (𝓝 (generalizedAsymptoticC a b k)) :=
  generalizedAsymptoticC_limit' a b k

end DLMF.Hypergeometric
