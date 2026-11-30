/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import Carlson.Elliptic.AGMSecondKind
import DLMF.EllipticIntegrals.SymmetricQuadratic
import DLMF.Elliptic.Basic.Amplitude
import DLMF.EllipticIntegrals.LegendrePrincipalValue
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LandenAmplitude
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.EllipticIntegrals.SymmetricConnection
import DLMF.EllipticIntegrals.SymmetricRelations.LegendreAndBulirsch
import DLMF.EllipticIntegrals.Connection.CompleteIntegrals
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.LegendreDefinitions
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.Elliptic.AGM
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# The AGM sequences and the integral for the AGM

The arithmetic–geometric mean sequences, the integral for `1 / AGM`, the AGM computation of the
complete integrals (DLMF §19.8(i)) and the descending Landen transformation (DLMF §19.8(ii)).

## Main definitions

* `agmSeqA`, `agmSeqG`: DLMF's arithmetic and geometric means `aₙ`, `gₙ` (DLMF 19.8.1).
* `agmSeqC`: `cₙ = √(aₙ² - gₙ²)` (DLMF 19.8.2).
* `agmPiSeq`, `agmPiEps`: the sequences `pₙ, εₙ, Qₙ` of DLMF 19.8.8.

## Main results

* `agmSeq_succ`, `tendsto_agmSeq`: the recursion 19.8.1 and convergence to `M(a₀, g₀)`.
* `agmSeqC_succ`: DLMF 19.8.3.
* `inv_agm_eq_integral`: `1/M(a₀, g₀)` as an integral (DLMF 19.8.4).
* `completeEllipticK_eq_pi_div_agm`, `completeEllipticE_eq_agm`: `K` and `E` by the AGM
  (DLMF 19.8.5, 19.8.6).
* `completeEllipticPi_eq_agm`, `completeEllipticPi_eq_agm_of_one_lt`: `Π(α², k)` by the AGM
  (DLMF 19.8.7, 19.8.9–19.8.10).
* `landen_descending_amplitude`: the descending Landen modulus and amplitude (DLMF 19.8.11).
* `completeElliptic_landen_descending_ofReal`, `completeElliptic_landen_descending`: the
  descending Landen transformation of `K` and `E` for real and complex `k` (DLMF 19.8.12).
* `incompleteElliptic_landen_descending`, `incompleteEllipticPi_landen_descending`:
  DLMF 19.8.13–19.8.15.

## Implementation notes

* The sequences `agmSeqA`, `agmSeqG` are read off Mathlib's `NNReal.agmSequences` (which lists
  `(g_{n+1}, a_{n+1})`), and `M(a₀, g₀)` is Mathlib's `NNReal.agm`.
* DLMF 19.8.5 for complex `k` with real `k² < 1` follows from the real
  `DLMF.Elliptic.Real.completeEllipticKOfParameter_eq_pi_div_agm`. DLMF 19.8.6 is proved from
  `lean-codes`' `Carlson.hasSum_agmA_zero` and `Carlson.carlsonRE_eq_agm` (Carlson, Exercises
  9.5-3/9.5-4), with `E(k) = (π/2) R_E(1, k'²)` and `K(k) = (π/2) R_K(1, k'²)` from 19.25.1, for all
  real `k² < 1`.
* The incomplete descending Landen identities use the derivative of
  `φ + arctan(k' tan φ)` and the formulas of
  `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LandenAmplitude`.
* The descending Landen transformation is stated for real `0 < k < 1` and real amplitudes, as in
  DLMF's notes. DLMF 19.8.12 for real `k² < 1` comes from the real
  `Real.completeEllipticKOfParameter_landen_descending` and
  `Real.completeEllipticEOfParameter_landen_descending`, and for complex `k` with
  `1 - k² ∈ ℂ \ (-∞, 0]` from the real case by the identity theorem.

## References

* NIST DLMF §19.8.

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### §19.8(i) Gauss's arithmetic-geometric mean -/

/-- DLMF's arithmetic means `aₙ` (19.8.1): `a₀`, `a_{n+1} = (aₙ + gₙ)/2`. -/
@[expose,
  dlmf 19.8.E1]
def agmSeqA (a₀ g₀ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => a₀
  | n + 1 => (NNReal.agmSequences a₀ g₀ n).2

/-- DLMF's geometric means `gₙ` (19.8.1): `g₀`, `g_{n+1} = √(aₙ gₙ)`. -/
@[expose,
  dlmf 19.8.E1]
def agmSeqG (a₀ g₀ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => g₀
  | n + 1 => (NNReal.agmSequences a₀ g₀ n).1

/-- DLMF 19.8.2: `cₙ = √(aₙ² - gₙ²)`. -/
@[expose,
  dlmf 19.8.E2]
def agmSeqC (a₀ g₀ : ℝ≥0) (n : ℕ) : ℝ :=
  Real.sqrt ((agmSeqA a₀ g₀ n : ℝ) ^ 2 - (agmSeqG a₀ g₀ n : ℝ) ^ 2)

/-- DLMF 19.8.1: the recursion `a_{n+1} = (aₙ + gₙ)/2`, `g_{n+1} = √(aₙ gₙ)`. -/
@[dlmf 19.8.E1]
theorem agmSeq_succ (a₀ g₀ : ℝ≥0) (n : ℕ) :
    agmSeqA a₀ g₀ (n + 1) = (agmSeqA a₀ g₀ n + agmSeqG a₀ g₀ n) / 2 ∧
      agmSeqG a₀ g₀ (n + 1) = NNReal.sqrt (agmSeqA a₀ g₀ n * agmSeqG a₀ g₀ n) := by
  cases n with
  | zero => simp [agmSeqA, agmSeqG, NNReal.agmSequences_zero]
  | succ n =>
    simp only [agmSeqA, agmSeqG, NNReal.agmSequences_succ']
    exact ⟨by rw [add_comm], by rw [mul_comm]⟩

/-- DLMF §19.8(i): `aₙ` and `gₙ` converge to the common limit `M(a₀, g₀)` (Mathlib's
`NNReal.agm`). -/
@[dlmf 19.8.E1]
theorem tendsto_agmSeq (a₀ g₀ : ℝ≥0) :
    Tendsto (agmSeqA a₀ g₀) atTop (𝓝 (NNReal.agm a₀ g₀)) ∧
      Tendsto (agmSeqG a₀ g₀) atTop (𝓝 (NNReal.agm a₀ g₀)) := by
  constructor
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact NNReal.tendsto_agmSequences_snd_agm
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact NNReal.tendsto_agmSequences_fst_agm

/-- If `g₀ ≤ a₀`, the geometric means of the AGM never exceed the arithmetic means. -/
private lemma agmSeqG_le_agmSeqA {a₀ g₀ : ℝ≥0} (h : g₀ ≤ a₀) (n : ℕ) :
    agmSeqG a₀ g₀ n ≤ agmSeqA a₀ g₀ n := by
  cases n with
  | zero => exact h
  | succ n => exact NNReal.agmSequences_fst_le_snd n n

/-- If `a₀ > 0`, all arithmetic means of the AGM are positive. -/
private lemma agmSeqA_pos {a₀ g₀ : ℝ≥0} (h : 0 < a₀) (n : ℕ) : 0 < agmSeqA a₀ g₀ n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [(agmSeq_succ a₀ g₀ n).1]
    exact div_pos (add_pos_of_pos_of_nonneg ih (by simp)) two_pos

/-- DLMF 19.8.3: for `0 < g₀ ≤ a₀`, `c_{n+1} = (aₙ - gₙ)/2 = cₙ²/(4a_{n+1})`. -/
@[dlmf 19.8.E3]
theorem agmSeqC_succ {a₀ g₀ : ℝ≥0} (hg : 0 < g₀) (h : g₀ ≤ a₀) (n : ℕ) :
    agmSeqC a₀ g₀ (n + 1) = ((agmSeqA a₀ g₀ n : ℝ) - agmSeqG a₀ g₀ n) / 2 ∧
      agmSeqC a₀ g₀ (n + 1) = agmSeqC a₀ g₀ n ^ 2 / (4 * agmSeqA a₀ g₀ (n + 1)) := by
  have hle := agmSeqG_le_agmSeqA h n
  have hpos := agmSeqA_pos (g₀ := g₀) (lt_of_lt_of_le hg h) n
  set a : ℝ := (agmSeqA a₀ g₀ n : ℝ) with ha
  set g : ℝ := (agmSeqG a₀ g₀ n : ℝ) with hgdef
  have hle' : g ≤ a := by exact_mod_cast hle
  have hg0 : 0 ≤ g := (agmSeqG a₀ g₀ n).2
  have ha0 : 0 < a := by exact_mod_cast hpos
  have hA : (agmSeqA a₀ g₀ (n + 1) : ℝ) = (a + g) / 2 := by
    rw [(agmSeq_succ a₀ g₀ n).1]; push_cast; rfl
  have hG : (agmSeqG a₀ g₀ (n + 1) : ℝ) = Real.sqrt (a * g) := by
    rw [(agmSeq_succ a₀ g₀ n).2, Real.coe_sqrt]; push_cast; rfl
  have h1 : agmSeqC a₀ g₀ (n + 1) = (a - g) / 2 := by
    rw [agmSeqC, hA, hG, Real.sq_sqrt (by positivity)]
    rw [show ((a + g) / 2) ^ 2 - a * g = ((a - g) / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  refine ⟨h1, ?_⟩
  rw [h1, agmSeqC, Real.sq_sqrt (by nlinarith), hA]
  field_simp
  ring

/-- DLMF 19.8.4 (second form): for `a₀, g₀ > 0`,
`1/M(a₀, g₀) = (1/π) ∫₀^∞ dt/√(t(t + a₀²)(t + g₀²))`. The first form,
`1/M = (2/π) ∫₀^{π/2} dθ/√(a₀² cos²θ + g₀² sin²θ)`, is the existing
`DLMF.Elliptic.agmIntegral_eq_pi_div_two_div_agm`. The proof goes through
`Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm` from lean-codes. -/
@[dlmf 19.8.E4]
theorem inv_agm_eq_integral {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) :
    1 / (NNReal.agm a₀ g₀ : ℝ) =
      1 / π *
        ∫ t in Ioi (0 : ℝ), (t * (t + (a₀ : ℝ) ^ 2) * (t + (g₀ : ℝ) ^ 2)) ^ (-(1 / 2) : ℝ) := by
  have ha' : (0 : ℝ) < a₀ := ha
  have hg' : (0 : ℝ) < g₀ := hg
  have hy : (((a₀ : ℝ) : ℂ) ^ 2) ∈ slitPlane := by
    rw [← ofReal_pow]; exact ofReal_mem_slitPlane.2 (by positivity)
  have hz : (((g₀ : ℝ) : ℂ) ^ 2) ∈ slitPlane := by
    rw [← ofReal_pow]; exact ofReal_mem_slitPlane.2 (by positivity)
  have hK := Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm ha hg
  have hRF := symmetricEllipticRF_zero_left hy hz
  rw [symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hy hz)] at hRF
  have hRK : Carlson.carlsonR (-(1 / 2)) ![1 / 2, 1 / 2] ![((a₀ : ℝ) : ℂ) ^ 2, ((g₀ : ℝ) : ℂ) ^ 2] =
      Carlson.TwoVariable.carlsonRK (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) := by
    unfold Carlson.TwoVariable.carlsonRK Carlson.TwoVariable.pair
    congr 1; ring
  rw [hRK, hK, symmetricEllipticRF] at hRF
  have hint : ∫ t in Ioi (0 : ℝ),
      (carlsonRootProduct 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) t)⁻¹ =
      ((∫ t in Ioi (0 : ℝ),
        (t * (t + (a₀ : ℝ) ^ 2) * (t + (g₀ : ℝ) ^ 2)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [carlsonRootProduct, add_zero]
    rw [show (((a₀ : ℝ) : ℂ) ^ 2) = (((a₀ : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (((g₀ : ℝ) : ℂ) ^ 2) = (((g₀ : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_add, ← ofReal_add,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht'.le, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
      ← ofReal_mul, ← ofReal_mul, ← ofReal_inv,
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
  rw [hint] at hRF
  have hM : (0 : ℝ) < NNReal.agm a₀ g₀ := NNReal.agm_pos ha hg
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  apply ofReal_injective
  push_cast
  have hM' : ((NNReal.agm a₀ g₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  field_simp at hRF ⊢
  linear_combination -hRF

/-- DLMF 19.8.5: `K(k) = π/(2M(1, k'))` for `-∞ < k² < 1` (complex `k` with real `k² = m < 1`,
`k' = √(1 - m)`). -/
@[dlmf 19.8.E5]
theorem completeEllipticK_eq_pi_div_agm {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m < 1) :
    completeEllipticK k = π / (2 * (NNReal.agm 1 (NNReal.sqrt (1 - m).toNNReal) : ℝ)) := by
  rw [completeEllipticK_eq_ofReal hk hm.le,
      DLMF.Elliptic.Real.completeEllipticKOfParameter_eq_pi_div_agm hm]
  push_cast; rfl

/-- Bridge between lean-codes' `Carlson.agmSeq` and DLMF's `agmSeqA`, `agmSeqG`. -/
private lemma agmSeq_eq_agmSeqA_agmSeqG (a₀ g₀ : ℝ≥0) (n : ℕ) :
    Carlson.agmSeq a₀ g₀ n = ((agmSeqA a₀ g₀ n : ℝ), (agmSeqG a₀ g₀ n : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Carlson.agmSeq_succ, ih, (agmSeq_succ a₀ g₀ n).1, (agmSeq_succ a₀ g₀ n).2]
    simp [Carlson.agmStep, Real.coe_sqrt]

/-- `c_{n+1}² = a_{n+1}² - g_{n+1}²` for the AGM sequences (DLMF 19.8.2). -/
private lemma agmSeqC_sq_succ (a₀ g₀ : ℝ≥0) (n : ℕ) :
    agmSeqC a₀ g₀ (n + 1) ^ 2 =
      (agmSeqA a₀ g₀ (n + 1) : ℝ) ^ 2 - (agmSeqG a₀ g₀ (n + 1) : ℝ) ^ 2 := by
  have hle : agmSeqG a₀ g₀ (n + 1) ≤ agmSeqA a₀ g₀ (n + 1) :=
    NNReal.agmSequences_fst_le_snd n n
  have hle' : (agmSeqG a₀ g₀ (n + 1) : ℝ) ≤ agmSeqA a₀ g₀ (n + 1) := by exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ agmSeqG a₀ g₀ (n + 1) := NNReal.coe_nonneg _
  rw [agmSeqC, Real.sq_sqrt (by nlinarith)]

/-- DLMF 19.8.6: for real `m = k² < 1`, `a₀ = 1`, `g₀ = k'`,
`E(k) = (π/(2M(1, k')))(a₀² - ∑ₙ 2^{n-1} cₙ²)
= K(k)(a₁² - ∑_{n≥2} 2^{n-1} cₙ²)`.
The differences `cₙ² = aₙ² - gₙ²` of DLMF 19.8.2 are signed real quantities:
in particular `c₀² = k² = m` also when `m < 0`. -/
@[dlmf 19.8.E6]
theorem completeEllipticE_eq_agm {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m < 1) :
    let g₀ : ℝ≥0 := NNReal.sqrt (1 - m).toNNReal
    HasSum (fun n : ℕ => (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((agmSeqA 1 g₀ n : ℝ) ^ 2 - (agmSeqG 1 g₀ n : ℝ) ^ 2))
        (1 - (completeEllipticE k).re * (2 * (NNReal.agm 1 g₀ : ℝ)) / π) ∧
      completeEllipticE k = completeEllipticK k * ((agmSeqA 1 g₀ 1 : ℝ) ^ 2 -
        ∑' n : ℕ, (2 : ℝ) ^ (n + 1) * agmSeqC 1 g₀ (n + 2) ^ 2 : ℝ) := by
  intro g₀
  have hm1 : 0 < 1 - m := by linarith
  have hg₀ : ((g₀ : ℝ)) = Real.sqrt (1 - m) := by
    simp [g₀, Real.coe_sqrt, Real.coe_toNNReal _ hm1.le]
  have hgpos : (0 : ℝ) < g₀ := by rw [hg₀]; exact Real.sqrt_pos.2 hm1
  have hg2 : ((g₀ : ℝ) : ℂ) ^ 2 = 1 - k ^ 2 := by
    rw [hk, hg₀, ← ofReal_pow, Real.sq_sqrt hm1.le]; push_cast; ring
  have hslit : 1 - k ^ 2 ∈ slitPlane := by
    rw [hk, ← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.2 hm1
  have hg2s : ((g₀ : ℝ) : ℂ) ^ 2 ∈ slitPlane := hg2 ▸ hslit
  have h1s : ((1 : ℝ) : ℂ) ^ 2 ∈ slitPlane := by simp
  -- `E = (π/2) R_E(1, g₀²)` and `K = (π/2) R_K(1, g₀²)`
  have hE : completeEllipticE k = (π / 2) *
      Carlson.carlsonRE (((1 : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) := by
    rw [(completeEllipticE_eq_symmetricElliptic hslit).1, ← hg2,
      symmetricEllipticRG_zero_eq_carlsonRE hg2s one_mem_slitPlane,
      carlsonRE_comm_of_mem_slitPlane hg2s one_mem_slitPlane]
    push_cast; ring_nf
  have hK : completeEllipticK k =
      (π / 2) * Carlson.TwoVariable.carlsonRK (((1 : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) := by
    rw [completeEllipticK_eq_symmetricEllipticRF hslit, ← hg2,
      symmetricEllipticRF_zero_eq_carlsonRK hg2s one_mem_slitPlane,
      Carlson.TwoVariable.carlsonRK_comm hg2s one_mem_slitPlane]
    push_cast; rw [one_pow]
  have hRK : Carlson.TwoVariable.carlsonRK (((1 : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) =
      ((NNReal.agm 1 g₀ : ℝ) : ℂ)⁻¹ := by
    have := Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm (x := 1) (y := g₀) one_pos
      (by exact_mod_cast hgpos)
    simpa using this
  have hMpos : (0 : ℝ) < NNReal.agm 1 g₀ := by
    exact_mod_cast NNReal.agm_pos one_pos (by exact_mod_cast hgpos)
  have hM0 : ((NNReal.agm 1 g₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hMpos.ne'
  have hseq : ∀ n, Carlson.agmSeq (1 : ℝ≥0) g₀ n =
      ((agmSeqA 1 g₀ n : ℝ), (agmSeqG 1 g₀ n : ℝ)) := agmSeq_eq_agmSeqA_agmSeqG 1 g₀
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · have h := Carlson.hasSum_agmA_zero (x := 1) (y := g₀) one_pos hgpos
    rw [hRK] at h
    have hA0 : Carlson.agmA 1 g₀ 0 = 2 * (Carlson.carlsonRE (((1 : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2)
        - ((NNReal.agm 1 g₀ : ℝ) : ℂ)⁻¹) := by
      simp only [Carlson.agmA, Carlson.agmX, Carlson.agmY, Carlson.agmSeq_zero]
      rw [hRK]; push_cast; ring
    rw [hA0] at h
    have h2 := h.mul_left (-(((NNReal.agm 1 g₀ : ℝ) : ℂ)) / 2)
    have h3 : HasSum (fun n : ℕ => (((2 : ℝ) ^ ((n : ℤ) - 1) *
        ((agmSeqA 1 g₀ n : ℝ) ^ 2 - (agmSeqG 1 g₀ n : ℝ) ^ 2) : ℝ) : ℂ))
        (1 - completeEllipticE k * (2 * ((NNReal.agm 1 g₀ : ℝ) : ℂ)) / π) := by
      convert h2 using 1
      · funext n
        have e : (1 : ℝ) = ((1 : ℝ≥0) : ℝ) := rfl
        simp only [Carlson.agmX, Carlson.agmY]
        rw [show ((1 : ℝ)) = ((1 : ℝ≥0) : ℝ) from rfl, hseq n]
        push_cast
        rw [zpow_sub₀ (two_ne_zero), zpow_natCast, zpow_one]
        field_simp
        ring
      · rw [hE]; field_simp; ring
    have h4 := Complex.reCLM.hasSum h3
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h4
    convert h4 using 1
    rw [show (2 * ((NNReal.agm 1 g₀ : ℝ) : ℂ)) =
        ((2 * (NNReal.agm 1 g₀ : ℝ) : ℝ) : ℂ) by push_cast; ring,
      show (π : ℂ) = ((π : ℝ) : ℂ) from rfl]
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.re_mul_ofReal]
  · have h := Carlson.carlsonRE_eq_agm (x := 1) (y := g₀) one_pos hgpos
    rw [hE, hK, h]
    simp only [Carlson.agmX, Carlson.agmY]
    rw [show ((1 : ℝ)) = ((1 : ℝ≥0) : ℝ) from rfl]
    simp only [hseq]
    have hc : ∀ n : ℕ, agmSeqC 1 g₀ (n + 2) ^ 2 =
        (agmSeqA 1 g₀ (n + 2) : ℝ) ^ 2 - (agmSeqG 1 g₀ (n + 2) : ℝ) ^ 2 :=
      fun n => agmSeqC_sq_succ 1 g₀ (n + 1)
    simp only [hc]
    rw [Complex.ofReal_sub, Complex.ofReal_tsum]
    push_cast
    ring

/-- The sequences `(pₙ, εₙ, Qₙ)` of DLMF 19.8.8 with `a₀ = 1`, `g₀`, initial `p₀`, `Q₀ = 1`:
`p_{n+1} = (pₙ² + aₙgₙ)/(2pₙ)`, `εₙ = (pₙ² - aₙgₙ)/(pₙ² + aₙgₙ)`, `Q_{n+1} = Qₙεₙ/2`
(returned as `(pₙ, Qₙ)`; `εₙ` is `agmPiEps`). -/
@[expose,
  dlmf 19.8.E8]
def agmPiSeq (g₀ : ℝ≥0) (p₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (p₀, 1)
  | n + 1 =>
    let p := (agmPiSeq g₀ p₀ n).1
    let Q := (agmPiSeq g₀ p₀ n).2
    let ag : ℝ := agmSeqA 1 g₀ n * agmSeqG 1 g₀ n
    ((p ^ 2 + ag) / (2 * p), Q * ((p ^ 2 - ag) / (p ^ 2 + ag)) / 2)

/-- `εₙ = (pₙ² - aₙgₙ)/(pₙ² + aₙgₙ)` (DLMF 19.8.8). -/
@[expose,
  dlmf 19.8.E8]
def agmPiEps (g₀ : ℝ≥0) (p₀ : ℝ) (n : ℕ) : ℝ :=
  ((agmPiSeq g₀ p₀ n).1 ^ 2 - agmSeqA 1 g₀ n * agmSeqG 1 g₀ n) /
    ((agmPiSeq g₀ p₀ n).1 ^ 2 + agmSeqA 1 g₀ n * agmSeqG 1 g₀ n)

/-- Legendre's third-kind AGM sequence agrees with the complete Carlson sequence. -/
private lemma agmPiSeq_eq_agmP_agmQJ (g₀ : ℝ≥0) (p₀ : ℝ) (n : ℕ) :
    agmPiSeq g₀ p₀ n = (agmP 1 g₀ p₀ n, agmQJ 1 g₀ p₀ n) := by
  have hA (j : ℕ) : (agmSeqA 1 g₀ j : ℝ) = agmA 1 g₀ j := by cases j <;> rfl
  have hG (j : ℕ) : (agmSeqG 1 g₀ j : ℝ) = agmG 1 g₀ j := by cases j <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [agmPiSeq, ih, agmP, agmQJ, hA, hG]
    congr 1
    ring

/-- On the real parameter domain, the Legendre AGM starts with the positive complementary
modulus and its square is `1 - m`. -/
private lemma pos_and_sq_agm_comodulus {m : ℝ} (hm : m < 1) :
    let g₀ := NNReal.sqrt (1 - m).toNNReal
    0 < g₀ ∧ (g₀ : ℝ) ^ 2 = 1 - m := by
  intro g₀
  have hm0 : 0 < 1 - m := sub_pos.mpr hm
  have hcast : (g₀ : ℝ) = √(1 - m) := by
    simp only [g₀, Real.coe_sqrt, Real.coe_toNNReal _ hm0.le]
  exact ⟨NNReal.coe_pos.mp (by rw [hcast]; exact Real.sqrt_pos.2 hm0),
    hcast ▸ Real.sq_sqrt hm0.le⟩

/-- The Legendre AGM series converges and evaluates the corresponding complete Carlson integral
with positive characteristic parameter. -/
private lemma exists_hasSum_agmPiSeq_of_symmetricEllipticRJ {g₀ : ℝ≥0} (hg : 0 < g₀) {p₀ : ℝ}
    (hp : 0 < p₀) :
    ∃ S : ℝ, HasSum (fun n => (agmPiSeq g₀ p₀ n).2) S ∧
      symmetricEllipticRJ 0 (((g₀ : ℝ) : ℂ) ^ 2) 1 ((p₀ : ℂ) ^ 2) =
        ((3 * π / (4 * (NNReal.agm 1 g₀ : ℝ) * p₀ ^ 2) * S : ℝ) : ℂ) := by
  let c := 3 * π / (4 * (NNReal.agm 1 g₀ : ℝ) * p₀ ^ 2)
  have hM : (0 : ℝ) < NNReal.agm 1 g₀ := by exact_mod_cast NNReal.agm_pos one_pos hg
  have hc : 0 < c := by dsimp only [c]; positivity
  have H := symmetricEllipticRJ_zero_agm (a₀ := 1) one_pos hg hp
  have hs : Summable (fun n => c * agmQJ 1 g₀ p₀ n) := Complex.summable_ofReal.mp H.summable
  have hS := (summable_mul_left_iff hc.ne').mp hs
  refine ⟨∑' n, agmQJ 1 g₀ p₀ n, ?_, ?_⟩
  · simpa only [agmPiSeq_eq_agmP_agmQJ] using hS.hasSum
  · simp only [NNReal.coe_one, ofReal_one, one_pow] at H
    rw [← H.tsum_eq, ← Complex.ofReal_tsum, tsum_mul_left]

/-- DLMF 19.8.7: for `-∞ < k² < 1` (`k² = m` real) and real `α² < 1`, with
`a₀ = 1`, `g₀ = k'`, `p₀² = 1 - α²` (`p₀ = √(1 - α²)`) and `Q₀ = 1`,
`Π(α², k) = (π/(4M(1, k')))(2 + (α²/(1 - α²)) ∑ₙ Qₙ)`. -/
@[dlmf 19.8.E7]
theorem completeEllipticPi_eq_agm {k : ℂ} {m α2 : ℝ} (hk : k ^ 2 = m) (hm : m < 1) (hα : α2 < 1) :
    let g₀ : ℝ≥0 := NNReal.sqrt (1 - m).toNNReal
    ∃ S : ℝ, HasSum (fun n => (agmPiSeq g₀ (Real.sqrt (1 - α2)) n).2) S ∧
      completeEllipticPi α2 k = π / (4 * (NNReal.agm 1 g₀ : ℝ)) * (2 + α2 / (1 - α2) * S) := by
  intro g₀
  obtain ⟨hg, hgSq⟩ : 0 < g₀ ∧ (g₀ : ℝ) ^ 2 = 1 - m := pos_and_sq_agm_comodulus hm
  have hslit : 1 - k ^ 2 ∈ slitPlane := by
    rw [hk, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hm)
  have hgC : (((g₀ : ℝ) : ℂ) ^ 2) = 1 - k ^ 2 := by
    rw [← ofReal_pow, hgSq, ofReal_sub, ofReal_one, hk]
  let p := √(1 - α2)
  have hp : 0 < p := Real.sqrt_pos.2 (sub_pos.mpr hα)
  have hpsq : p ^ 2 = 1 - α2 := Real.sq_sqrt (sub_nonneg.mpr hα.le)
  obtain ⟨S, hS, hJ⟩ := exists_hasSum_agmPiSeq_of_symmetricEllipticRJ hg hp
  refine ⟨S, hS, ?_⟩
  have hpC : (p : ℂ) ^ 2 = ((1 - α2 : ℝ) : ℂ) := by exact_mod_cast hpsq
  have hK : symmetricEllipticRF 0 (1 - k ^ 2) 1 = π / (2 * (NNReal.agm 1 g₀ : ℝ)) :=
    (completeEllipticK_eq_symmetricEllipticRF hslit).symm.trans
      (completeEllipticK_eq_pi_div_agm hk hm)
  rw [completeEllipticPi_eq_symmetricEllipticRF_add_RJ hslit hα.ne, hK, ← hgC, ← hpC, hJ, hpsq]
  have hM : ((NNReal.agm 1 g₀ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by exact_mod_cast (NNReal.agm_pos one_pos hg).ne')
  have hαC : (1 - (α2 : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hα).ne'
  push_cast
  field_simp [hM, hαC]
  ring

/-- DLMF 19.8.9–19.8.10: for `-∞ < k² < 1` (`k² = m` real) and real
`1 < α²`, the Cauchy principal value is `Π(α², k) = (π/(4M(1, k'))) (k²/(k² - α²)) ∑ₙ Qₙ`,
with 19.8.8 started at `p₀² = 1 - k²/α²`. -/
@[dlmf 19.8.E9, dlmf 19.8.E10]
theorem completeEllipticPi_eq_agm_of_one_lt {k : ℂ} {m α2 : ℝ} (hk : k ^ 2 = m) (hm : m < 1)
    (hα : 1 < α2) :
    let g₀ : ℝ≥0 := NNReal.sqrt (1 - m).toNNReal
    ∃ S : ℝ, HasSum (fun n => (agmPiSeq g₀ (Real.sqrt (1 - m / α2)) n).2) S ∧
      completeEllipticPi α2 k = π / (4 * (NNReal.agm 1 g₀ : ℝ)) * (m / (m - α2)) * S := by
  intro g₀
  obtain ⟨hg, hgSq⟩ : 0 < g₀ ∧ (g₀ : ℝ) ^ 2 = 1 - m := pos_and_sq_agm_comodulus hm
  have hslit : 1 - k ^ 2 ∈ slitPlane := by
    rw [hk, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hm)
  have hgC : (((g₀ : ℝ) : ℂ) ^ 2) = 1 - k ^ 2 := by
    rw [← ofReal_pow, hgSq, ofReal_sub, ofReal_one, hk]
  have hα0 : 0 < α2 := by linarith
  have hcomp : SymmetricThirdKindEndpoint.negativeParameterCompanion 1 (1 - α2) (1 - m) =
      1 - m / α2 := by
    dsimp only [SymmetricThirdKindEndpoint.negativeParameterCompanion]
    have h : 1 - α2 - 1 = -α2 := by ring
    rw [h]
    field_simp [hα0.ne']
    ring
  have hmα : m < α2 := hm.trans hα
  have hP : 0 < 1 - m / α2 := sub_pos.mpr ((div_lt_one hα0).2 hmα)
  let p := √(1 - m / α2)
  have hp : 0 < p := Real.sqrt_pos.2 hP
  have hpsq : p ^ 2 = 1 - m / α2 := Real.sq_sqrt hP.le
  obtain ⟨S, hS, hJ⟩ := exists_hasSum_agmPiSeq_of_symmetricEllipticRJ hg hp
  refine ⟨S, hS, ?_⟩
  have H := SymmetricThirdKindEndpoint.negativeParameterCompanion_change
    (z := 1) (p := 1 - α2) (y := 1 - m) one_pos (sub_neg.mpr hα) (sub_pos.mpr hm)
  rw [hcomp] at H
  have hH : -(α2 : ℂ) * symmetricEllipticRJ 0 (1 - k ^ 2) 1 ((1 - α2 : ℝ) : ℂ) -
      ((m / α2 : ℝ) : ℂ) * symmetricEllipticRJ 0 (1 - k ^ 2) 1 ((1 - m / α2 : ℝ) : ℂ) =
      3 * symmetricEllipticRF 0 (1 - k ^ 2) 1 := by
    rw [show 1 - α2 - 1 = -α2 by ring, show 1 - m / α2 - 1 = -(m / α2) by ring] at H
    rw [show ((1 - m : ℝ) : ℂ) = 1 - k ^ 2 by rw [hk, ofReal_sub, ofReal_one]] at H
    simpa only [ofReal_one, ofReal_neg, sub_eq_add_neg, neg_mul] using H
  have hPi : completeEllipticPi α2 k =
      -((m / α2 : ℝ) : ℂ) / 3 *
        symmetricEllipticRJ 0 (1 - k ^ 2) 1 ((1 - m / α2 : ℝ) : ℂ) := by
    rw [completeEllipticPi_eq_symmetricEllipticRF_add_RJ hslit hα.ne']
    linear_combination -(1 / 3 : ℂ) * hH
  have hpC : (p : ℂ) ^ 2 = ((1 - m / α2 : ℝ) : ℂ) := by exact_mod_cast hpsq
  rw [hPi, ← hgC, ← hpC, hJ, hpsq]
  have hM : ((NNReal.agm 1 g₀ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by exact_mod_cast (NNReal.agm_pos one_pos hg).ne')
  have hαC : (α2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα0.ne'
  have hmαC : ((m : ℂ) - α2) ≠ 0 := by exact_mod_cast (sub_neg.mpr hmα).ne
  have hαmC : ((α2 : ℂ) - m) ≠ 0 := by exact_mod_cast (sub_pos.mpr hmα).ne'
  push_cast
  rw [show 1 - (m : ℂ) / α2 = ((α2 : ℂ) - m) / α2 by field_simp [hαC]]
  field_simp [hM, hαC, hmαC, hαmC]
  ring

/-! ### §19.8(ii) Landen transformations -/

/-- For real `k` with `k² ≤ 1`, the principal `k' = √(1 - k²)` is the real square root. -/
private lemma jacobiComodulus_ofReal_of_sq_le {k : ℝ} (hk : k ^ 2 ≤ 1) :
    jacobiComodulus k = (Real.sqrt (1 - k ^ 2) : ℂ) := by
  rw [jacobiComodulus, Real.sqrt_eq_rpow, show (1 : ℂ) - (k : ℂ) ^ 2 = ((1 - k ^ 2 : ℝ) : ℂ) by
    push_cast; ring, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by linarith)]

/-- DLMF 19.8.11 (descending Landen modulus and amplitude): for real `0 < k < 1` and
`0 < φ < π/2`, with `k₁ = (1 - k')/(1 + k')`, the two expressions for `φ₁` agree:
`sin(φ + arctan(k' tan φ)) = (1 + k') sin φ cos φ/√(1 - k² sin²φ)`, and `k₁ < k`. -/
@[dlmf 19.8.E11]
theorem landen_descending_amplitude {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) :
    Real.sin (φ + Real.arctan (Real.sqrt (1 - k ^ 2) * Real.tan φ)) =
        (1 + Real.sqrt (1 - k ^ 2)) * Real.sin φ * Real.cos φ /
          Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2) ∧
      (1 - Real.sqrt (1 - k ^ 2)) / (1 + Real.sqrt (1 - k ^ 2)) < k := by
  set s := Real.sqrt (1 - k ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsn := Real.sin_sq_add_cos_sq φ
  constructor
  · set u := s * Real.tan φ
    rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    have h1 : 1 + u ^ 2 = (1 - k ^ 2 * Real.sin φ ^ 2) / Real.cos φ ^ 2 := by
      simp only [u, Real.tan_eq_sin_div_cos]
      field_simp
      nlinarith [hs2, hsn]
    have hpos : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by
      nlinarith [Real.sin_sq_le_one φ, sq_nonneg (Real.sin φ)]
    rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc.le]
    have hq : 0 < Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2) := Real.sqrt_pos.2 hpos
    simp only [u, Real.tan_eq_sin_div_cos]
    field_simp
  · have h1 : 1 ≤ 1 + s := by linarith
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- DLMF 19.8.12 (descending Landen transformation of the complete integrals) for real `k` with
`k² < 1`: `K(k) = (1 + k₁)K(k₁)` and `E(k) = (1 + k')E(k₁) - k'K(k)`,
`k₁ = (1 - k')/(1 + k')`. -/
@[dlmf 19.8.E12]
theorem completeElliptic_landen_descending_ofReal {k : ℝ} (hk : k ^ 2 < 1) :
    let kp := jacobiComodulus k
    let k₁ := (1 - kp) / (1 + kp)
    completeEllipticK k = (1 + k₁) * completeEllipticK k₁ ∧
      completeEllipticE k = (1 + kp) * completeEllipticE k₁ - kp * completeEllipticK k := by
  intro kp k₁
  set s := Real.sqrt (1 - k ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg k])
  have hkp : kp = s := jacobiComodulus_ofReal_of_sq_le hk.le
  have hk₁ : k₁ = (((1 - s) / (1 + s) : ℝ) : ℂ) := by
    simp only [k₁, hkp]; push_cast; rfl
  have hr : ((1 - s) / (1 + s)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]; nlinarith
  have hm : 1 - (k ^ 2) = s ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  have hsq : Real.sqrt (1 - k ^ 2) = s := rfl
  rw [hk₁, hkp, completeEllipticK_eq_ofReal (m := k ^ 2) (by push_cast; ring) hk.le,
    completeEllipticK_eq_ofReal (m := ((1 - s) / (1 + s)) ^ 2) (by push_cast; ring) hr,
    completeEllipticE_eq_ofReal (m := k ^ 2) (by push_cast; ring) hk.le,
    completeEllipticE_eq_ofReal (m := ((1 - s) / (1 + s)) ^ 2) (by push_cast; ring) hr]
  have h1 := DLMF.Elliptic.Real.completeEllipticKOfParameter_landen_descending hk
  have h2 := DLMF.Elliptic.Real.completeEllipticEOfParameter_landen_descending hk
  rw [hsq] at h1 h2
  constructor
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring

/-- For `ℜ c > 0`, `1 - ((1 - c)/(1 + c))² = 4c/(1 + c)²` has positive real part. -/
theorem one_sub_landen_sq_mem_slitPlane {c : ℂ} (hc : 0 < c.re) :
    1 - ((1 - c) / (1 + c)) ^ 2 ∈ slitPlane := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have h1c : 1 + c ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  set D := c + 2 + c⁻¹ with hD
  have hDre : 0 < D.re := by
    have : 0 < (c⁻¹).re := by
      rw [inv_re]; exact div_pos hc (normSq_pos.2 hc0)
    rw [inv_re] at this
    simp only [hD, add_re]; norm_num; linarith
  have hD0 : D ≠ 0 := fun h => by simp [h] at hDre
  have hw : 1 - ((1 - c) / (1 + c)) ^ 2 = 4 * D⁻¹ := by
    have hD' : D = (1 + c) ^ 2 / c := by rw [hD]; field_simp; ring
    rw [hD', inv_div]; field_simp; ring
  rw [hw]
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have : 0 < (D⁻¹).re := by rw [inv_re]; exact div_pos hDre (normSq_pos.2 hD0)
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, re_ofReal_mul]; positivity

/-- DLMF 19.8.12 for complex `k` in the principal domain `1 - k² ∈ ℂ \ (-∞, 0]`:
`K(k) = (1 + k₁)K(k₁)`, `E(k) = (1 + k')E(k₁) - k'K(k)`. -/
@[dlmf 19.8.E12]
theorem completeElliptic_landen_descending {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) :
    let kp := jacobiComodulus k
    let k₁ := (1 - kp) / (1 + kp)
    completeEllipticK k = (1 + k₁) * completeEllipticK k₁ ∧
      completeEllipticE k = (1 + kp) * completeEllipticE k₁ - kp * completeEllipticK k := by
  intro kp k₁
  set U := {k : ℂ | 1 - k ^ 2 ∈ slitPlane} with hU
  have hD := differentiableOn_completeEllipticK_completeEllipticE
  have hre : ∀ k ∈ U, 0 < (jacobiComodulus k).re := fun k hk => Carlson.re_cpow_half_pos hk
  have hne : ∀ k ∈ U, 1 + jacobiComodulus k ≠ 0 := fun k hk h => by
    have := congrArg re h; simp at this; linarith [hre k hk]
  have hc : DifferentiableOn ℂ jacobiComodulus U := fun k hk =>
    (differentiableAt_jacobiComodulus hk).differentiableWithinAt
  set φ : ℂ → ℂ := fun k => (1 - jacobiComodulus k) / (1 + jacobiComodulus k) with hφ
  have hφd : DifferentiableOn ℂ φ U :=
    ((differentiableOn_const 1).sub hc).div ((differentiableOn_const 1).add hc) hne
  have hmaps : MapsTo φ U U := fun k hk => one_sub_landen_sq_mem_slitPlane (hre k hk)
  constructor
  · exact eq_of_differentiableOn_of_eq_on_Ioo hD.1
        (g := fun k => (1 + φ k) * completeEllipticK (φ k))
      (((differentiableOn_const 1).add hφd).mul (hD.1.comp hφd hmaps))
      (fun x h0 h1 => (completeElliptic_landen_descending_ofReal (k := x) (by nlinarith)).1) hk
  · exact eq_of_differentiableOn_of_eq_on_Ioo hD.2
      (g := fun k => (1 + jacobiComodulus k) * completeEllipticE (φ k) -
        jacobiComodulus k * completeEllipticK k)
      ((((differentiableOn_const 1).add hc).mul (hD.2.comp hφd hmaps)).sub (hc.mul hD.1))
      (fun x h0 h1 => (completeElliptic_landen_descending_ofReal (k := x) (by nlinarith)).2) hk

namespace Real

/-- The real Landen identities after parameterizing the original parameter by `1 - r²`. -/
private lemma incompleteElliptic_landen_descending {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (1 - r ^ 2) =
      (1 + r)⁻¹ * DLMF.Elliptic.Real.incompleteEllipticFOfParameter
        (φ + _root_.Real.arctan (r * _root_.Real.tan φ)) (((1 - r)/(1 + r))^ 2) ∧
    DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ (1 - r ^ 2) =
      (1 + r) / 2 * DLMF.Elliptic.Real.incompleteEllipticEOfParameter
        (φ + _root_.Real.arctan (r * _root_.Real.tan φ)) (((1 - r)/(1 + r))^ 2) -
      r * DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (1 - r ^ 2) +
      (1 - r) / 2 * _root_.Real.sin (φ + _root_.Real.arctan (r * _root_.Real.tan φ)) := by
  let l : ℝ := (1 - r)/(1 + r)
  let A : ℝ → ℝ := fun t => t + _root_.Real.arctan (r * _root_.Real.tan t)
  let D : ℝ → ℝ := fun t => _root_.Real.sqrt (_root_.Real.cos t ^ 2 + r ^ 2 * _root_.Real.sin t ^ 2)
  let F₁ : ℝ → ℝ := fun t => DLMF.Elliptic.Real.incompleteEllipticFOfParameter t (1 - r ^ 2)
  let F₂ : ℝ → ℝ := fun t =>
    (1 + r)⁻¹ * DLMF.Elliptic.Real.incompleteEllipticFOfParameter (A t) (l ^ 2)
  let E₁ : ℝ → ℝ := fun t => DLMF.Elliptic.Real.incompleteEllipticEOfParameter t (1 - r ^ 2)
  let E₂ : ℝ → ℝ := fun t =>
    (1 + r) / 2 * DLMF.Elliptic.Real.incompleteEllipticEOfParameter (A t) (l ^ 2) -
    r * DLMF.Elliptic.Real.incompleteEllipticFOfParameter t (1 - r ^ 2) +
      (1 - r) / 2 * _root_.Real.sin (A t)
  have hm : 1 - r ^ 2 < 1 := by nlinarith [sq_pos_of_pos hr]
  have hp : 0 < 1 + r := by linarith
  have hl : l ^ 2 < 1 := by
    dsimp only [l]
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith [hr]
  have hDF (m : ℝ) (hm : m < 1) (t : ℝ) :
      HasDerivAt (fun t => DLMF.Elliptic.Real.incompleteEllipticFOfParameter t m)
        (_root_.Real.sqrt (1-m*_root_.Real.sin t ^ 2))⁻¹ t := by
    have h := DLMF.Elliptic.Real.hasDerivAt_incompleteEllipticFOfParameter hm t
    rwa [_root_.Real.rpow_neg (TauCeti.one_sub_mul_sin_sq_pos hm t).le,
      ← _root_.Real.sqrt_eq_rpow] at h
  have hDE (m : ℝ) (hm : m < 1) (t : ℝ) :
      HasDerivAt (fun t => DLMF.Elliptic.Real.incompleteEllipticEOfParameter t m)
        (_root_.Real.sqrt (1-m*_root_.Real.sin t ^ 2)) t := by
    simpa only [← _root_.Real.sqrt_eq_rpow] using
      DLMF.Elliptic.Real.hasDerivAt_incompleteEllipticEOfParameter hm t
  have hd (t : ℝ) (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
      HasDerivAt F₁ (D t)⁻¹ t ∧ HasDerivAt F₂ (D t)⁻¹ t ∧
      HasDerivAt E₁ (D t) t ∧ HasDerivAt E₂ (D t) t := by
    have hc : 0 < _root_.Real.cos t := _root_.Real.cos_pos_of_mem_Ioo ht
    have hD : 0 < D t := by dsimp only [D]; positivity
    have hDs : D t ^ 2 = _root_.Real.cos t ^ 2 + r ^ 2 * _root_.Real.sin t ^ 2 := by
      dsimp only [D]
      rw [_root_.Real.sq_sqrt (by positivity)]
    have hH : 0 < _root_.Real.cos t ^ 2 + r * _root_.Real.sin t ^ 2 := by positivity
    have hroot : _root_.Real.sqrt (1-(1 - r ^ 2)*_root_.Real.sin t ^ 2) = D t := by
      congr 1
      nlinarith [_root_.Real.sin_sq_add_cos_sq t]
    have hrootl : _root_.Real.sqrt (1 - l ^ 2 * _root_.Real.sin (A t) ^ 2) =
        (_root_.Real.cos t ^ 2 + r * _root_.Real.sin t ^ 2) / D t :=
      _root_.Real.sqrt_one_sub_landen_mul_sin_sq hr hc
    have hA : HasDerivAt A (1 + r/(_root_.Real.cos t ^ 2+r ^ 2*_root_.Real.sin t ^ 2)) t :=
      _root_.Real.hasDerivAt_add_arctan_mul_tan hc.ne'
    refine ⟨by simpa only [hroot] using hDF (1 - r ^ 2) hm t, ?_,
      by simpa only [hroot] using hDE (1 - r ^ 2) hm t, ?_⟩
    · convert ((hDF (l ^ 2) hl (A t)).comp t hA).const_mul (1 + r)⁻¹ using 1
      · rfl
      · rw [hrootl]
        rw [← hDs]
        field_simp [hp.ne', hD.ne', hH.ne']
        nlinarith [hDs, _root_.Real.sin_sq_add_cos_sq t]
    · convert ((((hDE (l ^ 2) hl (A t)).comp t hA).const_mul ((1 + r) / 2)).sub
        ((hDF (1 - r ^ 2) hm t).const_mul r)).add ((hA.sin).const_mul ((1 - r) / 2)) using 1
      · rfl
      · rw [hrootl, hroot]
        have hcos : _root_.Real.cos (A t) =
            (_root_.Real.cos t ^ 2 - r * _root_.Real.sin t ^ 2) / D t :=
          _root_.Real.cos_add_arctan_mul_tan hc
        rw [hcos, ← hDs]
        field_simp [hD.ne']
        nlinarith [_root_.Real.sin_sq_add_cos_sq t, hDs]
  have hzero : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := by constructor <;> linarith [_root_.Real.pi_pos]
  have hFeq := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hd t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).2.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).1.deriv.trans (hd t ht).2.1.deriv.symm) hzero (by
      simp [F₁, F₂, A, DLMF.Elliptic.Real.incompleteEllipticFOfParameter]) hφ
  have hEeq := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hd t ht).2.2.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).2.2.2.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).2.2.1.deriv.trans (hd t ht).2.2.2.deriv.symm) hzero (by
      simp [E₁, E₂, A, DLMF.Elliptic.Real.incompleteEllipticEOfParameter,
        DLMF.Elliptic.Real.incompleteEllipticFOfParameter]) hφ
  exact ⟨hFeq, hEeq⟩

end Real

/-- DLMF 19.8.13 (descending Landen transformation of `F`, `E`): for real
`0 < k < 1` and `0 < φ < π/2`, with `k₁ = (1 - k')/(1 + k')`, `φ₁ = φ + arctan(k' tan φ)`:
`F(φ, k) = ½(1 + k₁)F(φ₁, k₁)` and
`E(φ, k) = ½(1 + k')E(φ₁, k₁) - k'F(φ, k) + ½(1 - k') sin φ₁`. -/
@[dlmf 19.8.E13]
theorem incompleteElliptic_landen_descending {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) :
    let kp := Real.sqrt (1 - k ^ 2)
    let k₁ := (1 - kp) / (1 + kp)
    let φ₁ := φ + Real.arctan (kp * Real.tan φ)
    incompleteEllipticF φ k = (1 + k₁ : ℝ) / 2 * incompleteEllipticF φ₁ k₁ ∧
      incompleteEllipticE φ k = (1 + kp : ℝ) / 2 * incompleteEllipticE φ₁ k₁ - kp *
          incompleteEllipticF φ k +
        ((1 - kp) / 2 * Real.sin φ₁ : ℝ) := by
  let r : ℝ := Real.sqrt (1 - k ^ 2)
  let l : ℝ := (1 - r)/(1 + r)
  let A : ℝ := φ + Real.arctan (r * Real.tan φ)
  have hk2 : k ^ 2 < 1 := by nlinarith [hk0, hk1]
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hkr : k ^ 2 = 1 - r ^ 2 := by
    have hs : r ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - k ^ 2)
    linarith
  have hp : 0 < 1 + r := by linarith
  have hl : l ^ 2 < 1 := by
    dsimp only [l]
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith [hr]
  have hh := Real.incompleteElliptic_landen_descending hr (φ := φ) ⟨by linarith [Real.pi_pos], hφ1⟩
  have hc : (1+l)/2 = (1 + r)⁻¹ := by dsimp only [l]; field_simp [hp.ne']; ring
  dsimp only
  constructor
  · rw [incompleteEllipticF_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk2.le,
      incompleteEllipticF_eq_ofReal (m := l ^ 2) (by dsimp only [l, r]; push_cast; rfl) hl.le]
    have hFr : DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (k ^ 2) =
        (1+l)/2 * DLMF.Elliptic.Real.incompleteEllipticFOfParameter A (l ^ 2) := by
      rw [hkr, hc]
      exact hh.1
    exact_mod_cast hFr
  · rw [incompleteEllipticE_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk2.le,
      incompleteEllipticE_eq_ofReal (m := l ^ 2) (by dsimp only [l, r]; push_cast; rfl) hl.le,
      incompleteEllipticF_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk2.le]
    have hEr : DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ (k ^ 2) =
        (1 + r)/2 * DLMF.Elliptic.Real.incompleteEllipticEOfParameter A (l ^ 2) -
        r * DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (k ^ 2) +
        (1 - r) / 2 * _root_.Real.sin A := by
      rw [hkr]
      exact hh.2
    exact_mod_cast hEr

/-- Deprecated name of `incompleteElliptic_landen_descending`. -/
@[deprecated (since := "2026-11-28")]
alias incEllInt_landen_descending := incompleteElliptic_landen_descending

/-- DLMF 19.8.14–19.8.15: for real `0 < k < 1`, `0 < φ < π/2` and real `α²` with
`α² ≠ 1`, `α² ≠ k²`, with `ω² = (k² - α²)/(1 - α²)`, `α₁² = α²ω²/(1 + k')²`, `c₁ = csc²φ₁`
(Cauchy principal values where needed):
`2(k² - α²)Π(φ, α², k) = ((ω² - α²)/(1 + k'))Π(φ₁, α₁², k₁) + k²F(φ, k)
- (1 + k')α₁² R_C(c₁, c₁ - α₁²)`. -/
@[dlmf 19.8.E14, dlmf 19.8.E15]
theorem incompleteEllipticPi_landen_descending {k φ α2 : ℝ} (hk0 : 0 < k)
    (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) (hα1 : α2 ≠ 1) (hαk : α2 ≠ k ^ 2) :
    let kp := Real.sqrt (1 - k ^ 2)
    let k₁ := (1 - kp) / (1 + kp)
    let φ₁ := φ + Real.arctan (kp * Real.tan φ)
    let ω2 : ℝ := (k ^ 2 - α2) / (1 - α2)
    let α12 : ℝ := α2 * ω2 / (1 + kp) ^ 2
    let c₁ : ℝ := 1 / Real.sin φ₁ ^ 2
    (2 * (k ^ 2 - α2) : ℝ) * incompleteEllipticPi φ α2 k =
      ((ω2 - α2) / (1 + kp) : ℝ) * incompleteEllipticPi φ₁ α12 k₁ + (k ^ 2 : ℝ) *
          incompleteEllipticF φ k -
        ((1 + kp) * α12 : ℝ) * symmetricEllipticRC c₁ (c₁ - α12 : ℝ) := by
  sorry

end DLMF.EllipticIntegrals
