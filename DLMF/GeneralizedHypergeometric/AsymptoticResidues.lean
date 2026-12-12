/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialOperators
import DLMFMathlib.Analysis.Complex.BarnesResidue
public import TauCeti.Analysis.Contour.Residue.Basic
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
import DLMF.GeneralizedHypergeometric.BarnesRightKernel
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationBoundary
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGHypergeometric
import DLMF.GeneralizedHypergeometric.MeijerGRelations
import DLMF.GeneralizedHypergeometric.MeijerGResidues
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Barnes residues in generalized hypergeometric asymptotics

The algebraic terms of DLMF §16.11 are Barnes residues. Simple poles give the usual terms
of the algebraic series, and coincident poles contribute a polynomial in the logarithm.
For `p = q + 1` the residue series converges for `|z| > 1` on both sides of the cut.
-/

public section
open Complex Filter Set Finset
open scoped Topology Real
noncomputable section
namespace DLMF.Hypergeometric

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

/-- Gamma is analytic away from its poles. -/
private lemma analyticAt_Gamma_of_ne_neg_nat {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m) : AnalyticAt
    ℂ Gamma c := by
  have hU : IsOpen {s : ℂ | ∀ m : ℕ, s ≠ -m} := by
    simpa using BarnesResidue.isOpen_ne_sub_nat (0 : ℂ)
  exact DifferentiableOn.analyticAt
      (fun s hs => (differentiableAt_Gamma s hs).differentiableWithinAt)
    (hU.mem_nhds hc)

/-- Local pole factor of Gamma at `-m`. -/
@[expose]
noncomputable def gammaPoleFactor (m : ℕ) (x : ℂ) : ℂ :=
  Gamma (x + m + 1) / ∏ k ∈ range m, (x + k)

/-- The pole factor is analytic at its pole. -/
private lemma analyticAt_gammaPoleFactor (m : ℕ) :
    AnalyticAt ℂ (gammaPoleFactor m) (-m) := by
  unfold gammaPoleFactor
  apply AnalyticAt.div
  · have h1 : AnalyticAt ℂ Gamma ((-(m : ℂ)) + m + 1) := by
      rw [show (-(m : ℂ)) + m + 1 = 1 by ring]
      exact analyticAt_Gamma_of_ne_neg_nat (fun k hk => by
        have := congrArg Complex.re hk; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    exact (h1.comp_of_eq (f := fun x : ℂ => x + m + 1) (by fun_prop) rfl :)
  · fun_prop
  · rw [prod_ne_zero_iff]
    intro k hk
    have hk := Finset.mem_range.mp hk
    intro h
    have : (k : ℂ) = m := by linear_combination h
    exact absurd (by exact_mod_cast this : k = m) (by omega)

/-- Value of the pole factor at `-m`: the Gamma residue `(-1)^m/m!`. -/
private lemma gammaPoleFactor_neg_nat (m : ℕ) :
    gammaPoleFactor m (-m) = (-1) ^ m / m.factorial := by
  unfold gammaPoleFactor
  rw [show (-(m : ℂ)) + m + 1 = 1 by ring, Gamma_one]
  have : ∏ k ∈ range m, (-(m : ℂ) + k) = (-1) ^ m * m.factorial := by
    rw [← BarnesResidue.prod_sub_nat]; exact prod_congr rfl fun k _ => by ring
  rw [this]
  have h1 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp
  linear_combination (-1) * h1

/-- Near `-m`, Gamma is `(x+m)^(-1)` times the pole factor. -/
private lemma Gamma_eq_zpow_mul_gammaPoleFactor (m : ℕ) :
    ∀ᶠ x in 𝓝[≠] (-(m : ℂ)), Gamma x = (x - (-(m : ℂ))) ^ (-1 : ℤ) * gammaPoleFactor m x := by
  have hball' : ∀ᶠ x in 𝓝 (-(m : ℂ)), dist x (-(m : ℂ)) < 1 / 2 :=
    Metric.ball_mem_nhds _ (by norm_num)
  have hball : ∀ᶠ x in 𝓝 (-(m : ℂ)), ‖x - (-(m : ℂ))‖ < 1 / 2 :=
    hball'.mono fun x hx => by rwa [dist_eq_norm] at hx
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hne
  have hne : x ≠ -(m : ℂ) := hne
  have hnp : ∀ j : ℕ, j ≤ m → x + j ≠ 0 := by
    intro j hj h
    by_cases hjm : j = m
    · apply hne; subst hjm; linear_combination h
    · have hx' : x = -(j : ℂ) := by linear_combination h
      rw [hx'] at hx
      have : ‖(-(j : ℂ)) - (-(m : ℂ))‖ = |(m : ℝ) - j| := by
        rw [show (-(j : ℂ)) - (-(m : ℂ)) = (((m : ℝ) - j : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      rw [this] at hx
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - j| := by
        rcases lt_or_gt_of_ne hjm with h | h
        · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
        · omega
      linarith
  have hG := BarnesResidue.Gamma_add_nat_succ x m hnp
  unfold gammaPoleFactor
  rw [hG, prod_range_succ]
  have hxm : x + m ≠ 0 := hnp m le_rfl
  have hprod : ∏ k ∈ range m, (x + k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => hnp k (by have := Finset.mem_range.mp hk; omega)
  rw [show x - -(m : ℂ) = x + m by ring, zpow_neg_one]
  field_simp

/-- Gamma with its possible simple pole at `c` removed. -/
@[expose]
noncomputable def poleRemovedGamma (c : ℂ) (x : ℂ) : ℂ := by
  classical
  exact if h : ∃ m : ℕ, c = -m then gammaPoleFactor h.choose x else Gamma x

/-- The pole exponent of Gamma at `c`. -/
@[expose]
noncomputable def gammaPoleOrder (c : ℂ) : ℕ := by
  classical
  exact if ∃ m : ℕ, c = -m then 1 else 0

/-- The pole-removed Gamma function is analytic at its base point. -/
private lemma analyticAt_poleRemovedGamma (c : ℂ) : AnalyticAt ℂ (poleRemovedGamma c) c := by
  classical
  unfold poleRemovedGamma
  split_ifs with h
  · have := analyticAt_gammaPoleFactor h.choose
    rwa [← h.choose_spec] at this
  · push Not at h
    exact analyticAt_Gamma_of_ne_neg_nat h

/-- Gamma times its local pole power is the pole-removed Gamma function. -/
private lemma Gamma_mul_pow_gammaPoleOrder_eq (c : ℂ) :
    ∀ᶠ x in 𝓝[≠] c, Gamma x * (x - c) ^ gammaPoleOrder c = poleRemovedGamma c x := by
  classical
  unfold poleRemovedGamma gammaPoleOrder
  split_ifs with h
  · have hc := h.choose_spec
    have := Gamma_eq_zpow_mul_gammaPoleFactor h.choose
    rw [← hc] at this
    filter_upwards [this, self_mem_nhdsWithin] with x hx hne
    have hne : x - c ≠ 0 := sub_ne_zero.mpr hne
    rw [hx, zpow_neg_one, pow_one]
    field_simp
  · exact Eventually.of_forall fun x => by simp

/-- Value of the pole-removed Gamma function at a pole. -/
private lemma poleRemovedGamma_neg_nat (m : ℕ) :
    poleRemovedGamma (-(m : ℂ)) (-(m : ℂ)) = (-1) ^ m / m.factorial := by
  classical
  unfold poleRemovedGamma
  split_ifs with h
  · have hk : h.choose = m := by
      have := h.choose_spec
      exact_mod_cast (neg_inj.mp this).symm
    rw [hk, gammaPoleFactor_neg_nat]
  · exact absurd ⟨m, rfl⟩ h

/-- Away from poles nothing is removed. -/
private lemma poleRemovedGamma_of_ne_neg_nat {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m) :
    poleRemovedGamma c = Gamma := by
  classical
  unfold poleRemovedGamma
  funext x
  split_ifs with h
  · obtain ⟨m, hm⟩ := h; exact absurd hm (hc m)
  · rfl

/-- The pole exponent vanishes away from poles. -/
private lemma gammaPoleOrder_of_ne_neg_nat {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m) :
    gammaPoleOrder c = 0 := by
  classical
  unfold gammaPoleOrder
  split_ifs with h
  · obtain ⟨m, hm⟩ := h; exact absurd hm (hc m)
  · rfl

/-- The pole exponent is one at a pole. -/
private lemma gammaPoleOrder_neg_nat (m : ℕ) : gammaPoleOrder (-(m : ℂ)) = 1 := by
  classical
  unfold gammaPoleOrder
  split_ifs with h
  · rfl
  · exact absurd ⟨m, rfl⟩ h

/-- Local factorization of a finite Gamma product near any point. -/
private lemma prod_Gamma_mul_pow_eq_prod_poleRemovedGamma {p : ℕ} (a : Fin p → ℂ) (s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, (∏ i, Gamma (a i + s)) * (s - s₀) ^ (∑ i, gammaPoleOrder (a i + s₀)) =
      ∏ i, poleRemovedGamma (a i + s₀) (a i + s) := by
  have hmap : ∀ i, Tendsto (fun s => a i + s) (𝓝[≠] s₀) (𝓝[≠] (a i + s₀)) := by
    intro i
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_const.add continuous_id).tendsto s₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h; exact hs (add_left_cancel h)
  have hall : ∀ᶠ s in 𝓝[≠] s₀, ∀ i, Gamma (a i + s) * (s - s₀) ^ gammaPoleOrder (a i + s₀) =
      poleRemovedGamma (a i + s₀) (a i + s) := by
    rw [eventually_all]
    intro i
    filter_upwards [hmap i (Gamma_mul_pow_gammaPoleOrder_eq (a i + s₀))] with s hs
    rw [← hs]; congr 2; ring
  filter_upwards [hall] with s hs
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => hs i

/-- A shifted parameter Gamma product as a finite product. -/
private lemma gammaProduct_shiftParameters_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (s : ℂ) :
    gammaProduct (shiftParameters (parametersOfFin a) s) = ∏ i, Gamma (a i + s) := by
  simp [gammaProduct, shiftParameters, parametersOfFin, List.map_ofFn, List.prod_ofFn,
      Function.comp_def]

/-- The reciprocal lower Gamma block of the Barnes kernel is entire. -/
private lemma analyticAt_inv_gammaProduct_shiftParameters {q : ℕ} (b : Fin q → ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s => (gammaProduct (shiftParameters (parametersOfFin b) s))⁻¹) s₀ := by
  simp only [gammaProduct_shiftParameters_parametersOfFin, ← prod_inv_distrib]
  apply Finset.analyticAt_fun_prod
  intro i _
  have h : Differentiable ℂ (fun s : ℂ => (Gamma s)⁻¹) := by
    simpa [one_div] using differentiable_one_div_Gamma
  exact (h.analyticAt (b i + s₀)).comp_of_eq (f := fun s => b i + s) (by fun_prop) rfl

/-- The Barnes kernel near a point, after removing all Gamma poles from the upper block. -/
private lemma barnesKernelLog_eq_zpow_smul_poleRemoved {p q : ℕ} (a : Fin p → ℂ)
    (b : Fin q → ℂ) (w s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, barnesKernelLog (parametersOfFin a) (parametersOfFin b) w s =
      (s - s₀) ^ (-((∑ i, gammaPoleOrder (a i + s₀) : ℕ) : ℤ)) •
        ((∏ i, poleRemovedGamma (a i + s₀) (a i + s)) *
          (gammaProduct (shiftParameters (parametersOfFin b) s))⁻¹ * Gamma (-s) *
              Complex.exp (s * w)) := by
  filter_upwards [prod_Gamma_mul_pow_eq_prod_poleRemovedGamma a s₀,
      self_mem_nhdsWithin] with s hs hne
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [← hs, barnesKernelLog, gammaProduct_shiftParameters_parametersOfFin, zpow_neg,
      zpow_natCast, smul_eq_mul]
  field_simp

/-- Each vector parameter belongs to its multiset. -/
private lemma mem_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (i : Fin p) : a i ∈
    parametersOfFin a := by
  simp [parametersOfFin]

/-- The reflected Gamma factor is regular at every upper pole. -/
private lemma analyticAt_Gamma_neg_of_upper_pole {p : ℕ} (a : Fin p → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (j : Fin p) (k : ℕ) : AnalyticAt ℂ (fun s => Gamma (-s)) (-a j - k) := by
  have hnp : ∀ m : ℕ, -(-a j - k) ≠ -m := by
    intro m h
    apply ha (a j) (mem_parametersOfFin a j) (m + k)
    push_cast; linear_combination h
  exact (analyticAt_Gamma_of_ne_neg_nat hnp).comp_of_eq (f := fun s => -s) (by fun_prop) rfl

/-- The pole-removed Barnes kernel is analytic at an upper pole. -/
private lemma analyticAt_poleRemoved_barnesKernel {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (j : Fin p) (k : ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun s => (∏ i, poleRemovedGamma (a i + (-a j - k)) (a i + s)) *
      (gammaProduct (shiftParameters (parametersOfFin b) s))⁻¹ * Gamma (-s) *
          Complex.exp (s * w)) (-a j - k) := by
  have h1 : AnalyticAt ℂ (fun s => ∏ i, poleRemovedGamma (a i + (-a j - k)) (a i + s))
      (-a j - k) := by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_poleRemovedGamma _).comp_of_eq (f := fun s => a i + s) (by fun_prop) rfl
  exact ((h1.mul (analyticAt_inv_gammaProduct_shiftParameters b _)).mul
    (analyticAt_Gamma_neg_of_upper_pole a ha j k)).mul (by fun_prop)

/-- Gamma poles are simple. -/
private lemma gammaPoleOrder_le_one (c : ℂ) : gammaPoleOrder c ≤ 1 := by
  classical
  unfold gammaPoleOrder; split_ifs <;> omega

/-- The algebraic coefficients equal the corresponding simple Barnes residues. -/
@[dlmf 16.11.E2]
theorem generalizedH_simple_residue {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n)
    (w : ℂ) (j : Fin p) (k : ℕ) :
    generalizedHResidueLog a b w (-a j - k) = generalizedHTermLog a b w (j, k) := by
  classical
  set s₀ := -a j - k with hs₀
  have hnp : ∀ i, i ≠ j → ∀ m : ℕ, a i + s₀ ≠ -m := by
    intro i hij m h
    apply hdiff i j hij ((k : ℤ) - m)
    push_cast; linear_combination h
  have hj : a j + s₀ = -(k : ℂ) := by rw [hs₀]; ring
  have hN : ∑ i, gammaPoleOrder (a i + s₀) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, gammaPoleOrder_neg_nat,
      Finset.sum_eq_zero (fun i hi =>
          gammaPoleOrder_of_ne_neg_nat (hnp i (Finset.ne_of_mem_erase hi)))]
    rfl
  have hloc := barnesKernelLog_eq_zpow_smul_poleRemoved a b w s₀
  rw [hN] at hloc
  unfold generalizedHResidueLog
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by norm_num)
    (analyticAt_poleRemoved_barnesKernel a b ha j k w) hloc]
  norm_num
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [hj, poleRemovedGamma_neg_nat]
  rw [Finset.prod_congr rfl (fun i hi => by
    rw [poleRemovedGamma_of_ne_neg_nat (hnp i (Finset.ne_of_mem_erase hi))])]
  unfold generalizedHTermLog
  rw [add_comm (k : ℂ) (a j)]
  rw [Finset.prod_congr rfl (fun i _ => by rw [show a i + (-a j - k) = a i - a j - k by ring])]
  simp only [div_eq_mul_inv]
  ring

/-- A repeated pole contributes an exponential times a polynomial in the logarithm. -/
theorem generalizedH_resonant_log_polynomial {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a)) {s : ℂ} (hs : s ∈ generalizedHPoleSet a) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p - 1 ∧
      ∀ w : ℂ, generalizedHResidueLog a b w s = Complex.exp (s * w) * P.eval w := by
  classical
  obtain ⟨j, k, rfl⟩ := hs
  set s₀ := -a j - k with hs₀
  set N := ∑ i, gammaPoleOrder (a i + s₀) with hNdef
  have hj : a j + s₀ = -(k : ℂ) := by rw [hs₀]; ring
  have hN1 : 1 ≤ N := by
    have := Finset.single_le_sum (f := fun i => gammaPoleOrder (a i + s₀))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hj, gammaPoleOrder_neg_nat] at this
    exact this
  have hNp : N ≤ p := by
    calc N ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ => gammaPoleOrder_le_one _
      _ = p := by simp
  set G0 : ℂ → ℂ := fun s => (∏ i, poleRemovedGamma (a i + s₀) (a i + s)) *
      (gammaProduct (shiftParameters (parametersOfFin b) s))⁻¹ * Gamma (-s) with hG0
  have hG0a : AnalyticAt ℂ G0 s₀ := by
    have h1 : AnalyticAt ℂ (fun s => ∏ i, poleRemovedGamma (a i + s₀) (a i + s)) s₀ := by
      apply Finset.analyticAt_fun_prod
      intro i _
      exact (analyticAt_poleRemovedGamma _).comp_of_eq (f := fun s => a i + s) (by fun_prop) rfl
    exact (h1.mul (analyticAt_inv_gammaProduct_shiftParameters b _)).mul
        (analyticAt_Gamma_neg_of_upper_pole a ha j k)
  set n := N - 1 with hn
  refine ⟨∑ i ∈ range (n + 1), Polynomial.C ((n.choose i : ℂ) * iteratedDeriv i G0 s₀ /
    n.factorial) * Polynomial.X ^ (n - i), ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  · intro w
    have hloc := barnesKernelLog_eq_zpow_smul_poleRemoved a b w s₀
    unfold generalizedHResidueLog
    have hE : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s * w)) s₀ := by fun_prop
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) (hG0a.mul hE) hloc]
    have hidx : (-1 - -((N : ℕ) : ℤ)).toNat = n := by omega
    rw [hidx]
    have hL := iteratedDeriv_fun_mul (n := n) (x := s₀) hG0a.contDiffAt hE.contDiffAt
    have hexp : ∀ m, iteratedDeriv m (fun s : ℂ => Complex.exp (s * w)) s₀ =
        w ^ m * Complex.exp (s₀ * w) := by
      intro m
      have := congrFun (iteratedDeriv_cexp_const_mul m w) s₀
      simp only [mul_comm _ w] at this ⊢
      exact this
    rw [show (G0 * fun s => Complex.exp (s * w)) = fun s => G0 s * Complex.exp (s * w) from rfl, hL]
    simp only [hexp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_sum, smul_eq_mul]
    apply sum_congr rfl
    intro i _
    ring

section

/-- The interior Meijer value is the generalized hypergeometric function at minus the exponential.
-/
private theorem meijerHypergeomData_value_interior (a b : Multiset ℂ)
    (hCount : a.card ≤ b.card + 1) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b) {w : ℂ} (hw : |w.im| < π) :
    meijerGLog (meijerHypergeomData a.toList b.toList) w =
      gammaProduct a / gammaProduct b * generalizedHypergeometric a b (-exp w) := by
  have hExp := exp_mem_slitPlane_of_abs_im_lt hw
  have hCut : -exp w ∈ cutPlane := by
    apply mem_cutPlane.mpr
    simpa only [sub_neg_eq_add, ofReal_one] using
      TauCeti.ofReal_add_mem_slitPlane hExp (show (0 : ℝ) ≤ 1 by norm_num)
  have he := generalizedHypergeometric_meijerG a.toList b.toList (by simpa using hCount)
    (by simpa using ha) (by simpa using hb) hCut
  have hLog : log (exp w) = w := log_exp (neg_lt_of_abs_lt hw) (lt_of_abs_lt hw).le
  have hExp0 : -exp w ≠ 0 := neg_ne_zero.mpr (exp_ne_zero w)
  simp only [meijerHypergeomBranch, ite_eq_right hExp0, neg_neg, hLog, Multiset.coe_toList] at he
  rw [he]
  field_simp [gammaProduct_ne_zero ha, gammaProduct_ne_zero hb]


/-- The balanced data admit a convergent left contour in the prescribed region. -/
private theorem meijerHypergeomData_converges_balanced_left (a b : Multiset ℂ)
    (h : a.card = b.card + 1) (ha : LowerParametersRegular a) {w : ℂ} (hw : 0 < w.re) :
    MeijerGConvergesLog (meijerHypergeomData a.toList b.toList) w := by
  refine meijerG_converges_of_region (valid_meijerHypergeomData (by simpa using ha)) .leftLoop ?_
  right
  simp only [meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q, List.length_map,
    List.length_cons, Multiset.length_toList]
  exact ⟨h, by omega, hw⟩

set_option maxHeartbeats 650000 in
/-- The closed-region value agrees with the negative logarithmic hypergeometric branch. -/
private theorem meijerHypergeomData_value_closed (a b : Multiset ℂ)
    (hCount : a.card = b.card + 1) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b) {w : ℂ} (hw : 0 < w.re) (hIm : |w.im| ≤ π) :
    meijerGLog (meijerHypergeomData a.toList b.toList) w =
      gammaProduct a / gammaProduct b * generalizedHGNegativeLog a b w := by
  rcases lt_or_eq_of_le hIm with hInt | hEdge
  · have hnot : w.im ≠ π := fun he => (lt_of_abs_lt hInt).ne he
    rw [generalizedHGNegativeLog, ite_eq_right hnot]
    exact meijerHypergeomData_value_interior a b hCount.le ha hb hInt
  let P := meijerHypergeomData a.toList b.toList
  let C := gammaProduct a / gammaProduct b
  let ψ (y : ℝ) : ℂ := (w.re : ℂ) + (y : ℂ) * I
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hP : P.Valid := valid_meijerHypergeomData (by simpa using ha)
  have hψVal : ψ w.im = w := by apply Complex.ext <;> simp [ψ]
  have hE (y : ℝ) (hy : y = π ∨ y = -π) : -exp (ψ y) = (Real.exp w.re : ℂ) := by
    rcases hy with rfl | rfl <;> apply Complex.ext <;> simp [ψ, exp_re, exp_im]
  have hW : MeijerGConvergesLog P w := meijerHypergeomData_converges_balanced_left a b hCount ha hw
  have hMeijer : ContinuousAt (meijerGLog P) w :=
    (analyticOnNhd_meijerGLog P hP w hW).continuousAt
  have hFx : 1 < Real.exp w.re := Real.one_lt_exp_iff.mpr hw
  by_cases h : w.im = π
  · rw [generalizedHGNegativeLog, ite_eq_left h]
    let F : Filter ℝ := 𝓝[<] (π : ℝ)
    have hW' : ψ π = w := by simpa only [h] using hψVal
    have hMeijerLim : Tendsto (fun t : ℝ => meijerGLog P (ψ t)) F
        (𝓝 (meijerGLog P w)) := by
      apply hMeijer.tendsto.comp
      rw [← hW']
      exact hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hFxLim : Tendsto (fun t : ℝ => -exp (ψ t)) F
        (𝓝[{z : ℂ | z.im < 0}] (Real.exp w.re : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (f := fun t : ℝ => -exp (ψ t)) ?_ ?_
      · rw [← hE π (Or.inl rfl)]
        exact ((continuous_exp.comp hψ).neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
        have hSin := Real.sin_pos_of_mem_Ioo ht
        have hIm' : (ψ t).im = t := by simp [ψ]
        rw [neg_im, exp_im, hIm']
        exact neg_neg_of_pos (mul_pos (Real.exp_pos _) hSin)
    have hLowerLim := ((tendsto_generalizedHypergeometricLower_lower_cut hCount hFx).comp
      hFxLim).const_mul C
    have hAt : -exp w = (Real.exp w.re : ℂ) := hW' ▸ hE π (Or.inl rfl)
    rw [hAt]
    refine tendsto_nhds_unique_of_eventuallyEq hMeijerLim hLowerLim ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
    have hInt : |(ψ t).im| < π := by simpa [ψ, abs_of_pos ht.1] using ht.2
    have hZCut : -exp (ψ t) ∈ cutPlane := by
      apply mem_cutPlane.mpr
      simpa only [sub_neg_eq_add, ofReal_one] using
        TauCeti.ofReal_add_mem_slitPlane (exp_mem_slitPlane_of_abs_im_lt hInt)
          (show (0 : ℝ) ≤ 1 by norm_num)
    exact (meijerHypergeomData_value_interior a b hCount.le ha hb hInt).trans
      (congrArg (C * ·) (generalizedHypergeometricLower_eq_of_mem_cutPlane
        hCount.le hb hZCut).symm)
  · have h' : w.im = -π := by
      rcases le_or_gt 0 w.im with hnonneg | hneg
      · exact False.elim (h (by rwa [abs_of_nonneg hnonneg] at hEdge))
      · rw [abs_of_neg hneg] at hEdge
        linarith
    rw [generalizedHGNegativeLog, ite_eq_right h]
    let F : Filter ℝ := 𝓝[>] (-π : ℝ)
    have hW' : ψ (-π) = w := by simpa only [h'] using hψVal
    have hMeijerLim : Tendsto (fun t : ℝ => meijerGLog P (ψ t)) F
        (𝓝 (meijerGLog P w)) := by
      apply hMeijer.tendsto.comp
      rw [← hW']
      exact hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hFxLim : Tendsto (fun t : ℝ => -exp (ψ t)) F
        (𝓝[{z : ℂ | 0 < z.im}] (Real.exp w.re : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (f := fun t : ℝ => -exp (ψ t)) ?_ ?_
      · rw [← hE (-π) (Or.inr rfl)]
        exact ((continuous_exp.comp hψ).neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos Real.pi_pos)] with t ht
        have hSin := Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1
        have hIm' : (ψ t).im = t := by simp [ψ]
        rw [neg_im, exp_im, hIm']
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hSin)
    have hUpperLim := ((tendsto_generalizedHypergeometric_upper_cut hCount hFx).comp
      hFxLim).const_mul C
    have hAt : -exp w = (Real.exp w.re : ℂ) := hW' ▸ hE (-π) (Or.inr rfl)
    rw [hAt]
    refine tendsto_nhds_unique_of_eventuallyEq hMeijerLim hUpperLim ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos Real.pi_pos)] with t ht
    have hInt : |(ψ t).im| < π := by
      have ht' : -t < π := by linarith [ht.1]
      simpa [ψ, abs_of_neg ht.2] using ht'
    exact meijerHypergeomData_value_interior a b hCount.le ha hb hInt


open TauCeti.Contour

/-- The dual lower numerator block consists of the original upper parameters. -/
private theorem take_meijerHypergeomData_dual_bottom (A B : List ℂ) :
    ((meijerHypergeomData A B).dual.b.take (meijerHypergeomData A B).dual.m) = A := by
  simp only [meijerHypergeomData, MeijerGParameters.dual, List.map_map, Function.comp_def,
    sub_sub_cancel, List.map_id', List.take_length]

/-- Negation identifies the right poles of the dual with the generalized pole set. -/
private theorem balancedMeijer_rightPole_iff {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    {z : ℂ} :
    z ∈ rightPoleSet
      (meijerHypergeomData (parametersOfFin a).toList (parametersOfFin b).toList).dual ↔
      -z ∈ generalizedHPoleSet a := by
  simp only [rightPoleSet, generalizedHPoleSet, take_meijerHypergeomData_dual_bottom,
    Set.mem_ofPred_eq, Multiset.mem_toList, parametersOfFin, Multiset.mem_coe, List.mem_ofFn]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, n, rfl⟩
    exact ⟨i, n, by ring⟩
  · rintro ⟨i, n, he⟩
    exact ⟨a i, ⟨i, rfl⟩, n, by linear_combination -he⟩

/-- The pole-set equivalence induced by negation of the Barnes variable. -/
private def balancedMeijerRightPoleEquiv {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    generalizedHPoleSet a ≃ rightPoleSet
      (meijerHypergeomData (parametersOfFin a).toList (parametersOfFin b).toList).dual where
  toFun z := ⟨-z.1, (balancedMeijer_rightPole_iff a b).mpr (by simpa only [neg_neg] using z.2)⟩
  invFun z := ⟨-z.1, (balancedMeijer_rightPole_iff a b).mp z.2⟩
  left_inv z := Subtype.ext (neg_neg z.1)
  right_inv z := Subtype.ext (neg_neg z.1)

/-- The change of variable to the dual kernel reverses the residue sign. -/
private theorem eq_neg_meijerDual_residue {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (w z : ℂ) :
    generalizedHResidueLog a b w z =
      -residue (meijerGKernelLog
        (meijerHypergeomData (parametersOfFin a).toList (parametersOfFin b).toList).dual (-w))
        (-z) := by
  let P := meijerHypergeomData (parametersOfFin a).toList (parametersOfFin b).toList
  rw [generalizedHResidueLog]
  change residue (barnesKernelLog (parametersOfFin a) (parametersOfFin b) w) z = _
  have he : barnesKernelLog (parametersOfFin a) (parametersOfFin b) w =
      (fun t => meijerGKernelLog P.dual (-w) ((-1 : ℂ) * t)) := by
    funext t
    rw [neg_one_mul, meijerGKernelLog_dual_neg]
    simpa [P] using BarnesKernel.eq_meijerGKernelLog
      (parametersOfFin a).toList (parametersOfFin b).toList w t
  rw [he, residue_comp_const_mul, inv_neg, inv_one, neg_one_mul, neg_one_mul]

/-- The full H residue series converges to the continued function at `|z| > 1`, including
resonances and both closed cut sides. -/
@[dlmf 16.11.E6]
theorem generalizedH_balanced_converges {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    {w : ℂ} (hr : 0 < w.re) (hi : |w.im| ≤ Real.pi) :
    HasSum (fun s : generalizedHPoleSet a => generalizedHResidueLog a b w s)
      (gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w) := by
  let A := (parametersOfFin a).toList
  let B := (parametersOfFin b).toList
  let P := meijerHypergeomData A B
  have hP : P.Valid := valid_meijerHypergeomData (by simpa only [A, Multiset.coe_toList] using ha)
  have hPp : P.p = q + 1 := by
    simp [P, A, meijerHypergeomData, MeijerGParameters.p, parametersOfFin]
  have hPq : P.q = q + 1 := by
    simp [P, B, meijerHypergeomData, MeijerGParameters.q, parametersOfFin]
  have hCount : (parametersOfFin a).card = (parametersOfFin b).card + 1 := by simp [parametersOfFin]
  have hconv : MeijerGConvergesLog P w := by
    exact meijerHypergeomData_converges_balanced_left (parametersOfFin a) (parametersOfFin b)
      hCount ha hr
  have hRegD : MeijerGContourRegion P.dual .rightLoop (-w) := by
    right
    rw [MeijerGParameters.dual_p, MeijerGParameters.dual_q, hPp, hPq]
    exact ⟨rfl, by omega, by simpa only [neg_re, neg_lt_zero] using hr⟩
  have hConvD := meijerG_converges_of_region hP.dual .rightLoop hRegD
  have hVal := meijerG_inversion (w := -w) (by rwa [neg_neg]) hConvD
  rw [neg_neg] at hVal
  have hM : meijerGLog P.dual (-w) =
      gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w := by
    rw [← hVal]
    exact meijerHypergeomData_value_closed (parametersOfFin a) (parametersOfFin b)
      hCount ha hb hr hi
  have hpqD : P.dual.p = P.dual.q := by
    rw [MeijerGParameters.dual_p, MeijerGParameters.dual_q, hPp, hPq]
  have hpD : 1 ≤ P.dual.p := by rw [MeijerGParameters.dual_p, hPq]; omega
  have hwD : (-w).re < 0 := by simpa only [neg_re, neg_lt_zero] using hr
  have hSum := meijerG_hasSum_neg_residue_rightPoleSet P.dual hP.dual hpqD hpD hwD
  rw [hM] at hSum
  have H := (balancedMeijerRightPoleEquiv a b).hasSum_iff.mpr hSum
  exact H.congr_fun (fun z => (eq_neg_meijerDual_residue a b w z.1))

end

end DLMF.Hypergeometric
