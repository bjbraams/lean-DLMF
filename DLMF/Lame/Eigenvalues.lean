/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Elliptic.JacobiIdentities
public import DLMFMathlib.Analysis.ODE.SturmLiouville
public import DLMF.Lame.Basic.RecurrenceData
public import DLMF.Lame.Basic.SpectralData
import DLMFMathlib.Analysis.ODE.SturmOscillation
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMF.Elliptic.Basic.Jacobi
public import DLMF.Lame.Existence
public import DLMF.Lame.Polynomials.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.List.GetD

/-!
# Lamé functions: zeros, interlacing, orthogonality and stability (DLMF §§29.3, 29.9)

Properties of the eigenvalues `a^m_ν(k²)`, `b^m_ν(k²)` and the Lamé functions `Ec^m_ν`,
`Es^m_ν`: zeros, interlacing, duality, continued fractions, orthogonality, and the stability
criterion of DLMF §29.9. The existence of the eigenvalues and eigenfunctions, their
normalization and parity live in `DLMF.Lame.Existence`.

## Main results

* `Real.lameEc_zeros_Ioo`, `Real.lameEs_zeros_Ioo`, `Real.lameEc_zeros_Ico`,
  `Real.lameEs_zeros_Ico`: the zero counts of Table 29.3.2 and §29.3(iv).
* `Real.lameA_lt_lameA_succ`, `Real.lameA_lt_lameB_succ`, `Real.lameB_lt_lameB_succ`,
  `Real.lameB_lt_lameA_succ`: the interlacing 29.3.1–29.3.4.
* `Real.lameA_eq_lameB`, `Real.lameA_sub_lameB_mul_pos`: coalescence and sign,
  29.3.5–29.3.6.
* `Real.lameCF_A0_terminating`: the continued-fraction equation 29.3.10 for integer `ν`; the
  non-integer case is in `DLMF.Lame.FourierSeries.ContinuedFractions`.
* `Real.lameEc_even_orthogonal`, `Real.lameEc_odd_orthogonal`, `Real.lameEs_odd_orthogonal`,
  `Real.lameEs_even_orthogonal`: the orthogonality relations 29.3.19.
* `Real.not_isLameStable_iff`, `Real.not_isLameStable_iff_nat`: the stability criterion of
  DLMF §29.9.

## Implementation notes

The relations 29.3.7–29.3.8 between the moduli `k` and `√(1 - k²)` are proved from the Lamé
polynomials in `DLMF.Lame.Polynomials.Comodulus`.

The spectral theorems are proved from the separated Sturm–Liouville theory of
`DLMFMathlib.Analysis.ODE.SturmLiouville`, with Lamé's equation written as `w'' = (V - h) w` for
the even potential `V = ν(ν+1)k² sn²`; the definitions of `DLMF.Lame.Basic` are by choice from
them. The parities and periods follow by uniqueness for linear ODEs (`ODE.eq_of_linear_ode`)
and the symmetries `sn(-x) = -sn x`, `sn(2K - x) = sn x`; the orthogonality relations by
Green's identity for the Wronskian. The zero counts and the interlacing follow from Sturm's
oscillation theorem (`DLMFMathlib.Analysis.ODE.SturmOscillation`), applied on `[0, K]` and, for
29.3.1 and 29.3.3, to the problem on `[0, 2K]` with potential shifted by `K`.
-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set
open scoped Real Topology

noncomputable section

namespace DLMF.Lame

variable {h ν k : ℝ} {w : ℝ → ℝ}

/-! ### Zeros (Table 29.3.2) -/

/-- Sturm oscillation for the Lamé eigenfunctions: the `j`th eigenfunction of each boundary
type has exactly `j` zeros in `(0, K)`. -/
private lemma encard_zeros_lameEigenfunction (hk0 : 0 < k) (hk1 : k < 1)
    (odd0 oddK : Bool) (j : ℕ) :
    {x | x ∈ Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) ∧
      Real.lameEigenfunction ν k odd0 oddK j x = 0}.encard = j := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  obtain ⟨⟨hw, hbc, hne⟩, -, -⟩ :=
    Real.isNormalizedLameEigenfunction_lameEigenfunction hk0 hk1 odd0 oddK j
  have hN := Real.isNthLameEigenvalue_lameEigenvalue (ν := ν) hk0 hk1 odd0 oddK j
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  rw [ODE.encard_zeros_eq_encard_separatedSpectrum_inter_Iio_of_isSturmLiouvilleSolution
      (continuous_lamePotential hk) abs_lamePotential_le hK odd0 oddK hw hbc hne,
    ← lameSpectrum_eq_separatedSpectrum, ← hN.2.1.cast_ncard_eq, hN.2.2]

/-- A set of reals with extended cardinality `n` is finite with `ncard = n`. -/
private lemma finite_and_ncard_of_encard_eq {s : Set ℝ} {n : ℕ} (h : s.encard = n) :
    s.Finite ∧ s.ncard = n := by
  have hf : s.Finite := Set.finite_of_encard_eq_coe h
  refine ⟨hf, ?_⟩
  have := hf.cast_ncard_eq
  rw [h] at this
  exact_mod_cast this

/-- Zeros in `[0, 2K)` of a function symmetric about `K` up to a nonzero factor. -/
private lemma encard_zeros_Ico_of_reflection {w : ℝ → ℝ} {K : ℝ} (hK : 0 < K) {s : ℝ}
    (hsym : ∀ x, w (2 * K - x) = s * w x) {n : ℕ}
    (hA : {x | x ∈ Ioo 0 K ∧ w x = 0}.encard = n) :
    {x ∈ Ico 0 (2 * K) | w x = 0}.encard =
      2 * n + ((if w 0 = 0 then 1 else 0) + (if w K = 0 then 1 else 0) : ℕ) := by
  set ZA := {x | x ∈ Ioo 0 K ∧ w x = 0}
  have hZ : {x ∈ Ico 0 (2 * K) | w x = 0} = ({x | x = 0 ∧ w x = 0} ∪ ZA) ∪
      ({x | x = K ∧ w x = 0} ∪ (fun x => 2 * K - x) '' ZA) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ico, mem_union, mem_image, ZA, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx⟩
      rcases h0.eq_or_lt with h | h
      · exact Or.inl (Or.inl ⟨h.symm, hx⟩)
      rcases lt_trichotomy x K with h' | h' | h'
      · exact Or.inl (Or.inr ⟨⟨h, h'⟩, hx⟩)
      · exact Or.inr (Or.inl ⟨h', hx⟩)
      · refine Or.inr (Or.inr ⟨2 * K - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩)
        rw [hsym, hx, mul_zero]
    · rintro ((⟨rfl, hx⟩ | ⟨⟨h0, h1⟩, hx⟩) | (⟨rfl, hx⟩ | ⟨y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩))
      · exact ⟨⟨le_rfl, by linarith⟩, hx⟩
      · exact ⟨⟨h0.le, by linarith⟩, hx⟩
      · exact ⟨⟨hK.le, by linarith⟩, hx⟩
      · exact ⟨⟨by linarith, by linarith⟩, by rw [hsym, hy, mul_zero]⟩
  have hpt : ∀ a : ℝ, {x | x = a ∧ w x = 0}.encard = ((if w a = 0 then 1 else 0 : ℕ) : ℕ∞) := by
    intro a
    split_ifs with ha
    · rw [show {x | x = a ∧ w x = 0} = {a} from by
        ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ha⟩⟩]
      simp
    · rw [show {x | x = a ∧ w x = 0} = ∅ from by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact ha]
      simp
  have himg : ((fun x => 2 * K - x) '' ZA).encard = ZA.encard :=
    Set.InjOn.encard_image fun a _ b _ hab => by simpa using hab
  rw [hZ, encard_union_eq, encard_union_eq, encard_union_eq, himg, hpt, hpt, hA]
  · push_cast; ring
  · rw [Set.disjoint_left]; rintro x ⟨rfl, -⟩ ⟨y, ⟨⟨h0, h1⟩, -⟩, hy⟩; simp at hy; linarith
  · rw [Set.disjoint_left]; rintro x ⟨rfl, -⟩ ⟨⟨h0, h1⟩, -⟩; linarith
  · rw [Set.disjoint_left]
    rintro x (⟨rfl, -⟩ | ⟨⟨h0, h1⟩, -⟩) (⟨rfl, -⟩ | ⟨y, ⟨⟨h2, h3⟩, -⟩, hy⟩)
    · linarith
    · simp at hy; linarith
    · linarith
    · simp at hy; linarith

/-- Neumann and Dirichlet eigenvalues at `K` interlace (same condition at `0`):
`N_j < D_j < N_{j+1}`. -/
private lemma lameEigenvalue_interlace (hk0 : 0 < k) (hk1 : k < 1) (odd0 : Bool) (j : ℕ) :
    Real.lameEigenvalue ν k odd0 false j < Real.lameEigenvalue ν k odd0 true j ∧
      Real.lameEigenvalue ν k odd0 true j < Real.lameEigenvalue ν k odd0 false (j + 1) := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  set V := lamePotential ν k
  have hV : Continuous V := continuous_lamePotential hk
  have hB : ∀ x, |V x| ≤ |ν * (ν + 1)| * k ^ 2 := abs_lamePotential_le
  set Dset := {e | ODE.basicSolution V odd0 e K = 0}
  set Nset := {e | deriv (ODE.basicSolution V odd0 e) K = 0}
  have hD : Real.lameSpectrum ν k odd0 true = Dset := by
    rw [lameSpectrum_eq_separatedSpectrum, ODE.separatedSpectrum_true_eq hV]
  have hN : Real.lameSpectrum ν k odd0 false = Nset := by
    rw [lameSpectrum_eq_separatedSpectrum, ODE.separatedSpectrum_false_eq hV]
  have hfinD : ∀ c, (Dset ∩ Iio c).Finite := fun c => by
    rw [← hD, lameSpectrum_eq_separatedSpectrum];
        exact ODE.separatedSpectrum_inter_Iio_finite hV hB hK odd0 true c
  have hfinN : ∀ c, (Nset ∩ Iio c).Finite := fun c => by
    rw [← hN, lameSpectrum_eq_separatedSpectrum];
        exact ODE.separatedSpectrum_inter_Iio_finite hV hB hK odd0 false c
  have hfinDc : ∀ c, (Dset ∩ Iic c).Finite := fun c =>
    (hfinD (c + 1)).subset fun x hx => ⟨hx.1, lt_of_le_of_lt (mem_Iic.1 hx.2) (lt_add_one c)⟩
  have cnt : ∀ i, (Dset ∩ Iic (Real.lameEigenvalue ν k odd0 false i)).ncard = i := fun i => by
    have hNi := Real.isNthLameEigenvalue_lameEigenvalue (ν := ν) hk0 hk1 odd0 false i
    unfold Real.IsNthLameEigenvalue at hNi
    rw [hN] at hNi
    calc (Dset ∩ Iic (Real.lameEigenvalue ν k odd0 false i)).ncard
        = ODE.basicSolutionZeroCount V odd0 (Real.lameEigenvalue ν k odd0 false i) K :=
          (ODE.basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le hV hB hK hfinD _).symm
      _ = (Nset ∩ Iio (Real.lameEigenvalue ν k odd0 false i)).ncard :=
          ODE.basicSolutionZeroCount_eq_ncard_neumann_eigenvalues hV hB hK hfinD hfinN hNi.1
      _ = i := hNi.2.2
  have hDj := Real.isNthLameEigenvalue_lameEigenvalue (ν := ν) hk0 hk1 odd0 true j
  unfold Real.IsNthLameEigenvalue at hDj
  rw [hD] at hDj
  set d := Real.lameEigenvalue ν k odd0 true j
  have hins : (insert d (Dset ∩ Iio d)).ncard = j + 1 := by
    rw [Set.ncard_insert_of_notMem (by simp) hDj.2.1, hDj.2.2]
  constructor
  · by_contra hle
    push Not at hle
    have := Set.ncard_le_ncard (s := insert d (Dset ∩ Iio d))
      (t := Dset ∩ Iic (Real.lameEigenvalue ν k odd0 false j))
      (fun x hx => by
        rcases hx with rfl | ⟨hx1, hx2⟩
        · exact ⟨hDj.1, hle⟩
        · exact ⟨hx1, le_trans (le_of_lt hx2) hle⟩) (hfinDc _)
    rw [hins, cnt] at this
    omega
  · by_contra hle
    push Not at hle
    set e := Real.lameEigenvalue ν k odd0 false (j + 1)
    rcases hle.lt_or_eq with hlt | heq
    · have := Set.ncard_le_ncard (s := Dset ∩ Iic e) (t := Dset ∩ Iio d)
        (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hlt⟩) hDj.2.1
      rw [hDj.2.2, cnt] at this
      omega
    · have hNe := (Real.isNthLameEigenvalue_lameEigenvalue (ν := ν) hk0 hk1 odd0 false (j + 1)).1
      rw [hN] at hNe
      have hDe : ODE.basicSolution V odd0 e K = 0 := heq ▸ hDj.1
      exact ODE.basicSolution_ne_zero hV odd0 e
        (ODE.isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero hV
            (ODE.basicSolution_initial_and_isSol hV odd0 e).2.2 hDe hNe)

/-- Zeros in `(0, 2K)` of a function symmetric about `K` up to a factor. -/
private lemma encard_zeros_Ioo_of_reflection {w : ℝ → ℝ} {K : ℝ} (hK : 0 < K) {s : ℝ}
    (hsym : ∀ x, w (2 * K - x) = s * w x) {n : ℕ}
    (hA : {x | x ∈ Ioo 0 K ∧ w x = 0}.encard = n) :
    {x | x ∈ Ioo 0 (2 * K) ∧ w x = 0}.encard =
      2 * n + ((if w K = 0 then 1 else 0 : ℕ)) := by
  set ZA := {x | x ∈ Ioo 0 K ∧ w x = 0}
  have hZ : {x | x ∈ Ioo 0 (2 * K) ∧ w x = 0} =
      ZA ∪ ({x | x = K ∧ w x = 0} ∪ (fun x => 2 * K - x) '' ZA) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_image, ZA, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx⟩
      rcases lt_trichotomy x K with h' | h' | h'
      · exact Or.inl ⟨⟨h0, h'⟩, hx⟩
      · exact Or.inr (Or.inl ⟨h', hx⟩)
      · refine Or.inr (Or.inr ⟨2 * K - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩)
        rw [hsym, hx, mul_zero]
    · rintro (⟨⟨h0, h1⟩, hx⟩ | (⟨rfl, hx⟩ | ⟨y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩))
      · exact ⟨⟨h0, by linarith⟩, hx⟩
      · exact ⟨⟨hK, by linarith⟩, hx⟩
      · exact ⟨⟨by linarith, by linarith⟩, by rw [hsym, hy, mul_zero]⟩
  have hpt : {x | x = K ∧ w x = 0}.encard = ((if w K = 0 then 1 else 0 : ℕ) : ℕ∞) := by
    split_ifs with ha
    · rw [show {x | x = K ∧ w x = 0} = {K} from by
        ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ha⟩⟩]
      simp
    · rw [show {x | x = K ∧ w x = 0} = ∅ from by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact ha]
      simp
  have himg : ((fun x => 2 * K - x) '' ZA).encard = ZA.encard :=
    Set.InjOn.encard_image fun a _ b _ hab => by simpa using hab
  rw [hZ, encard_union_eq, encard_union_eq, himg, hpt, hA]
  · push_cast; ring
  · rw [Set.disjoint_left]; rintro x ⟨rfl, -⟩ ⟨y, ⟨⟨h0, h1⟩, -⟩, hy⟩; simp at hy; linarith
  · rw [Set.disjoint_left]
    rintro x ⟨⟨h0, h1⟩, -⟩ (⟨rfl, -⟩ | ⟨y, ⟨⟨h2, h3⟩, -⟩, hy⟩)
    · linarith
    · simp at hy; linarith

/-- Zeros of `x ↦ w(x - K)` in `(0, K)` correspond to those of `w` in `(0, K)` when
`w(-y) = s w(y)`. -/
private lemma encard_zeros_comp_sub {w : ℝ → ℝ} {K s : ℝ} (hpar : ∀ x, w (-x) = s * w x) :
    {x | x ∈ Ioo 0 K ∧ w (x - K) = 0}.encard = {x | x ∈ Ioo 0 K ∧ w x = 0}.encard := by
  have : {x | x ∈ Ioo 0 K ∧ w (x - K) = 0} =
      (fun x => K - x) '' {x | x ∈ Ioo 0 K ∧ w x = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx⟩
      refine ⟨K - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
      have := hpar (x - K)
      rw [neg_sub, hx, mul_zero] at this
      exact this
    · rintro ⟨y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [show K - y - K = -y by ring, hpar, hy, mul_zero]
  rw [this]
  exact Set.InjOn.encard_image fun a _ b _ hab => by simpa using hab

/-- The Lamé equation shifted by `K`. -/
private lemma isSturmLiouvilleSolution_comp_sub {V : ℝ → ℝ} {h K : ℝ} {w : ℝ → ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) :
    ODE.IsSturmLiouvilleSolution (fun x => V (x - K)) h (fun x => w (x - K)) := by
  have hd : deriv (fun x => w (x - K)) = fun x => deriv w (x - K) :=
    funext fun x => deriv_comp_sub_const (f := w) (a := K) (x := x)
  refine ⟨fun x => ((hw.1 (x - K)).hasDerivAt.comp_sub_const x K).differentiableAt,
    fun x => ?_⟩
  rw [hd]
  exact (hw.2 (x - K)).comp_sub_const x K

/-- `w'(-K) = 0` for a function with `w(-x) = s w(x)` and `w'(K) = 0`. -/
private lemma deriv_neg_eq_zero_of_parity {w : ℝ → ℝ} {K s : ℝ} (hw : Differentiable ℝ w)
    (hpar : ∀ x, w (-x) = s * w x) (hK : deriv w K = 0) : deriv w (-K) = 0 := by
  have h1 : deriv (fun x => w (-x)) K = -deriv w (-K) := deriv_comp_neg w K
  rw [show (fun x => w (-x)) = fun x => s * w x from funext hpar, deriv_const_mul _ (hw K),
    hK, mul_zero] at h1
  linarith

/-- In the problem on `[0, 2K]` with potential `V(x - K)` and Neumann conditions at both ends,
`a^m_ν` is an eigenvalue with exactly `m` smaller eigenvalues. -/
private lemma lameA_mem_separatedSpectrum_shift (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    Real.lameA ν m k ∈ ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) false false ∧
    (ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) false false ∩ Iio
          (Real.lameA ν m k)).encard = m := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  set E := fun x => Real.lameEc ν m x k with hE
  obtain ⟨hw, hb, hne⟩ := Real.lameEc_isLameEigenfunction hk0 hk1 m
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  have hpar := Real.lameEc_parity (ν := ν) hk0 hk1 m
  set u := fun x => E (x - K) with hu
  have hus := isSturmLiouvilleSolution_comp_sub (K := K) hw
  have hdu : ∀ x, deriv u x = deriv E (x - K) := fun x => deriv_comp_sub_const E K x
  simp only [Real.LameBoundary, Bool.false_eq_true, ↓reduceIte] at hb
  have hbc : ODE.SatisfiesSeparatedBC (2 * K) false false u := by
    simp only [ODE.SatisfiesSeparatedBC, Bool.false_eq_true, ↓reduceIte]
    rw [hdu, hdu, zero_sub, show 2 * K - K = K by ring]
    exact ⟨deriv_neg_eq_zero_of_parity hw.1 (fun x => (hpar x).1) hb.2, hb.2⟩
  have hune : u ≠ 0 := fun h0 => hne (funext fun y => by
    have := congrFun h0 (y + K); simpa [u] using this)
  have hmem : Real.lameA ν m k ∈
      ODE.separatedSpectrum (fun x => lamePotential ν k (x - K)) (2 * K) false false :=
    ⟨u, hus, hbc, hune⟩
  refine ⟨hmem, ?_⟩
  have hosc := ODE.encard_zeros_eq_encard_separatedSpectrum_inter_Iio_of_isSturmLiouvilleSolution
      (V := fun x => lamePotential ν k (x - K))
    ((continuous_lamePotential hk).comp (by fun_prop))
    (fun x => abs_lamePotential_le (x - K)) (by linarith) false false hus hbc hune
  rw [← hosc]
  have hZ := encard_zeros_Ioo_of_reflection (w := u) hK (s := (-1) ^ m)
    (fun x => by
      simp only [u]
      rw [show 2 * K - x - K = -(x - K) by ring]; exact (hpar _).1)
    (n := m / 2) (by
      refine (encard_zeros_comp_sub (w := E) (K := K) (fun x => (hpar x).1)).trans ?_
      exact encard_zeros_lameEigenfunction hk0 hk1 _ _ _)
  refine hZ.trans ?_
  simp only [u, sub_self]
  have hnz : deriv E 0 = 0 → E 0 ≠ 0 :=
    fun hd h0 => hne (ODE.isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero
        (continuous_lamePotential hk) hw h0 hd)
  have hmod := Nat.mod_two_of_bodd m
  cases hbo : m.bodd <;> rw [hbo] at hmod <;>
    simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hb <;> simp at hmod
  · simp only [hnz hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * (m / 2) + 0 = m by omega)
  · simp only [show E 0 = 0 from hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * (m / 2) + 1 = m by omega)

/-- In the problem on `[0, 2K]` with potential `V(x - K)` and Dirichlet conditions at both ends,
`b^m_ν` (`m ≥ 1`) is an eigenvalue with exactly `m - 1` smaller eigenvalues. -/
private lemma lameB_mem_separatedSpectrum_shift (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ} (hm : 1 ≤ m) :
    Real.lameB ν m k ∈ ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) true true ∧
    (ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) true true ∩ Iio (Real.lameB ν m k)).encard =
        (m - 1 : ℕ) := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  set E := fun x => Real.lameEs ν m x k with hE
  obtain ⟨hw, hb, hne⟩ := Real.lameEs_isLameEigenfunction hk0 hk1 m
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 m
  set u := fun x => E (x - K) with hu
  have hus := isSturmLiouvilleSolution_comp_sub (K := K) hw
  simp only [Real.LameBoundary, ↓reduceIte] at hb
  have hbc : ODE.SatisfiesSeparatedBC (2 * K) true true u := by
    simp only [ODE.SatisfiesSeparatedBC, ↓reduceIte, u]
    rw [zero_sub, show 2 * K - K = K by ring]
    refine ⟨?_, hb.2⟩
    show Real.lameEs ν m (-K) k = 0
    rw [(hpar K).1, show Real.lameEs ν m K k = 0 from hb.2, mul_zero]
  have hune : u ≠ 0 := fun h0 => hne (funext fun y => by
    have := congrFun h0 (y + K); simpa [u] using this)
  have hmem : Real.lameB ν m k ∈
      ODE.separatedSpectrum (fun x => lamePotential ν k (x - K)) (2 * K) true true :=
    ⟨u, hus, hbc, hune⟩
  refine ⟨hmem, ?_⟩
  have hosc := ODE.encard_zeros_eq_encard_separatedSpectrum_inter_Iio_of_isSturmLiouvilleSolution
      (V := fun x => lamePotential ν k (x - K))
    ((continuous_lamePotential hk).comp (by fun_prop))
    (fun x => abs_lamePotential_le (x - K)) (by linarith) true true hus hbc hune
  rw [← hosc]
  have hZ := encard_zeros_Ioo_of_reflection (w := u) hK (s := (-1) ^ (m + 1))
    (fun x => by
      simp only [u]
      rw [show 2 * K - x - K = -(x - K) by ring]; exact (hpar _).1)
    (n := (m - 1) / 2) (by
      refine (encard_zeros_comp_sub (w := E) (K := K) (fun x => (hpar x).1)).trans ?_
      exact encard_zeros_lameEigenfunction hk0 hk1 _ _ _)
  refine hZ.trans ?_
  simp only [u, sub_self]
  have hnz : deriv E 0 = 0 → E 0 ≠ 0 :=
    fun hd h0 => hne (ODE.isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero
        (continuous_lamePotential hk) hw h0 hd)
  have hmod := Nat.mod_two_of_bodd m
  cases hbo : m.bodd <;> rw [hbo] at hmod <;>
    simp only [hbo, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb <;>
    simp at hmod
  · simp only [show E 0 = 0 from hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m - 1 by omega)
  · simp only [hnz hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * ((m - 1) / 2) + 0 = m - 1 by omega)

/-- Table 29.3.2: `Ec^m_ν(x, k²)` has exactly `⌊m/2⌋` zeros in `(0, K)` (the "nonnegative
integer `m`" of the table for `Ec^{2m}`, `Ec^{2m+1}`). -/
@[dlmf 29.3.iv]
theorem Real.lameEc_zeros_Ioo (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    {x ∈ Set.Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEc ν m x k = 0}.Finite ∧
      {x ∈ Set.Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEc ν m x k =
          0}.ncard = m / 2 :=
  finite_and_ncard_of_encard_eq (encard_zeros_lameEigenfunction hk0 hk1 _ _ _)

/-- Table 29.3.2: `Es^m_ν(x, k²)` (`m ≥ 1`) has exactly `⌊(m - 1)/2⌋` zeros in `(0, K)`. -/
@[dlmf 29.3.iv]
theorem Real.lameEs_zeros_Ioo (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    {x ∈ Set.Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEs ν m x k = 0}.Finite ∧
      {x ∈ Set.Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEs ν m x k = 0}.ncard =
        (m - 1) / 2 :=
  finite_and_ncard_of_encard_eq (encard_zeros_lameEigenfunction hk0 hk1 _ _ _)

/-- §29.3(iv): the superscript `m` of `Ec^m_ν` is the number of zeros in `[0, 2K)`. -/
@[dlmf 29.3.iv]
theorem Real.lameEc_zeros_Ico (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    {x ∈ Set.Ico 0 (2 * Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEc ν m x
        k = 0}.Finite ∧
      {x ∈ Set.Ico 0 (2 * Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEc ν m x k =
          0}.ncard = m := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  obtain ⟨hw, hb, hne⟩ := Real.lameEc_isLameEigenfunction hk0 hk1 m
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  have hnz : ∀ x, deriv (fun x => Real.lameEc ν m x k) x = 0 → Real.lameEc ν m x k ≠ 0 :=
    fun x hd h0 => hne (ODE.isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero
        (continuous_lamePotential hk) hw h0 hd)
  refine finite_and_ncard_of_encard_eq ?_
  have hZ := encard_zeros_Ico_of_reflection (w := fun x => Real.lameEc ν m x k) hK (s := 1)
    (fun x => by rw [one_mul]; exact (Real.lameEc_parity hk0 hk1 m x).2.1)
    (encard_zeros_lameEigenfunction hk0 hk1 _ _ _)
  rw [hZ]
  simp only [Real.LameBoundary, Bool.false_eq_true, ↓reduceIte] at hb
  simp only [hnz _ hb.2, ↓reduceIte]
  have hmod := Nat.mod_two_of_bodd m
  cases hbo : m.bodd <;> rw [hbo] at hmod <;> simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hb
    <;> simp at hmod
  · simp only [hnz _ hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * (m / 2) + (0 + 0) = m by omega)
  · simp only [hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * (m / 2) + (1 + 0) = m by omega)

/-- §29.3(iv): the superscript `m` of `Es^m_ν` (`m ≥ 1`) is the number of zeros in `[0, 2K)`. -/
@[dlmf 29.3.iv]
theorem Real.lameEs_zeros_Ico (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ)
    (hm : 1 ≤ m) :
    {x ∈ Set.Ico 0 (2 * Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEs ν m x
        k = 0}.Finite ∧
      {x ∈ Set.Ico 0 (2 * Real.completeEllipticKOfParameter (k ^ 2)) | Real.lameEs ν m x k =
          0}.ncard = m := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hK := Real.completeEllipticKOfParameter_pos hk
  obtain ⟨hw, hb, hne⟩ := Real.lameEs_isLameEigenfunction hk0 hk1 m
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  have hnz : ∀ x, deriv (fun x => Real.lameEs ν m x k) x = 0 → Real.lameEs ν m x k ≠ 0 :=
    fun x hd h0 => hne (ODE.isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero
        (continuous_lamePotential hk) hw h0 hd)
  refine finite_and_ncard_of_encard_eq ?_
  have hZ := encard_zeros_Ico_of_reflection (w := fun x => Real.lameEs ν m x k) hK (s := -1)
    (fun x => by rw [neg_one_mul]; exact (Real.lameEs_parity hk0 hk1 m x).2.1)
    (encard_zeros_lameEigenfunction hk0 hk1 _ _ _)
  rw [hZ]
  simp only [Real.LameBoundary, ↓reduceIte] at hb
  simp only [hb.2, ↓reduceIte]
  have hmod := Nat.mod_two_of_bodd m
  cases hbo : m.bodd <;> rw [hbo] at hmod <;>
    simp only [hbo, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb <;>
    simp at hmod
  · simp only [hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * ((m - 1) / 2) + (1 + 1) = m by omega)
  · simp only [hnz _ hb.1, ↓reduceIte]
    exact_mod_cast (show 2 * ((m - 1) / 2) + (0 + 1) = m by omega)

/-! ### Distribution of the eigenvalues (§29.3(ii)) -/

/-- Interlacing 29.3.1: `a^m_ν(k²) < a^{m+1}_ν(k²)`. -/
@[dlmf 29.3.E1]
theorem Real.lameA_lt_lameA_succ (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    Real.lameA ν m k < Real.lameA ν (m + 1) k := by
  obtain ⟨-, h1⟩ := lameA_mem_separatedSpectrum_shift hk0 hk1 m
  obtain ⟨hm2, h2⟩ := lameA_mem_separatedSpectrum_shift hk0 hk1 (m + 1)
  by_contra hle
  push Not at hle
  have := Set.encard_le_encard (Set.inter_subset_inter_right
    (ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) false false) (Set.Iio_subset_Iio hle))
  rw [h1, h2] at this
  norm_cast at this
  omega

/-- Interlacing 29.3.2: `a^m_ν(k²) < b^{m+1}_ν(k²)`. -/
@[dlmf 29.3.E2]
theorem Real.lameA_lt_lameB_succ (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    Real.lameA ν m k < Real.lameB ν (m + 1) k := by
  have h := (lameEigenvalue_interlace (ν := ν) hk0 hk1 m.bodd (m / 2)).1
  rw [Real.lameA, Real.lameB, Nat.bodd_succ, Bool.not_not,
    show (m + 1 - 1) / 2 = m / 2 by omega]
  exact h

/-- Interlacing 29.3.3: `b^m_ν(k²) < b^{m+1}_ν(k²)`, `m ≥ 1`. -/
@[dlmf 29.3.E3]
theorem Real.lameB_lt_lameB_succ (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ}
    (hm : 1 ≤ m) : Real.lameB ν m k < Real.lameB ν (m + 1) k := by
  obtain ⟨-, h1⟩ := lameB_mem_separatedSpectrum_shift hk0 hk1 hm
  obtain ⟨-, h2⟩ := lameB_mem_separatedSpectrum_shift hk0 hk1 (by omega : 1 ≤ m + 1)
  by_contra hle
  push Not at hle
  have := Set.encard_le_encard (Set.inter_subset_inter_right
    (ODE.separatedSpectrum
        (fun x => lamePotential ν k (x - Real.completeEllipticKOfParameter (k ^ 2)))
      (2 * Real.completeEllipticKOfParameter (k ^ 2)) true true) (Set.Iio_subset_Iio hle))
  rw [h1, h2] at this
  norm_cast at this
  omega

/-- Interlacing 29.3.4: `b^m_ν(k²) < a^{m+1}_ν(k²)`, `m ≥ 1`. -/
@[dlmf 29.3.E4]
theorem Real.lameB_lt_lameA_succ (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ}
    (hm : 1 ≤ m) : Real.lameB ν m k < Real.lameA ν (m + 1) k := by
  have h := (lameEigenvalue_interlace (ν := ν) hk0 hk1 (!m.bodd) ((m - 1) / 2)).2
  rw [Real.lameA, Real.lameB, Nat.bodd_succ, show (m + 1) / 2 = (m - 1) / 2 + 1 by omega]
  exact h

/-- Coalescence 29.3.5: `a^m_ν(k²) = b^m_ν(k²)` for `ν = 0, 1, …, m - 1`. Admitted. -/
@[dlmf 29.3.E5]
theorem Real.lameA_eq_lameB (hk0 : 0 < k) (hk1 : k < 1) {m n : ℕ} (hn : n < m) :
    Real.lameA n m k = Real.lameB n m k := by
  sorry

/-- 29.3.6: if `ν ∉ {0, 1, …, m - 1}` then `(a^m_ν(k²) - b^m_ν(k²)) ν(ν-1)⋯(ν-m+1) > 0`
(`m ≥ 1`). Admitted. -/
@[dlmf 29.3.E6]
theorem Real.lameA_sub_lameB_mul_pos (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ}
    (hm : 1 ≤ m) (hνm : ∀ j : ℕ, j < m → ν ≠ j) :
    0 < (Real.lameA ν m k - Real.lameB ν m k) * ∏ j ∈ Finset.range m, (ν - j) := by
  sorry

/-! ### Continued fractions (§29.3(iii)) -/

/-- For a nonnegative integer `ν = n` the product `α_q γ_{q+1}` of the recurrence `A0`
(29.3.11–29.3.12) vanishes at `q = ⌊n/2⌋`: `γ_{q+1} = 0` for even `n`, `α_q = 0` for odd `n`. -/
theorem LameRecurrence.alpha_A0_mul_gamma_A0_natCast (n : ℕ) (k : ℝ) :
    LameRecurrence.A0.alpha n k (n / 2) * LameRecurrence.A0.gamma n k (n / 2 + 1) = 0 := by
  simp only [LameRecurrence.alpha, LameRecurrence.gamma]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [show 2 * q / 2 = q by omega]
    push_cast
    ring
  · rw [show (2 * q + 1) / 2 = q by omega]
    split_ifs with hq
    · subst hq; push_cast; ring
    · push_cast; ring

/-- For a nonnegative integer `ν = n` the right side of 29.3.10 (type `A0`) terminates: for
`p ≤ ⌊n/2⌋` its truncations at depth `d ≥ ⌊n/2⌋ - p` all agree. -/
theorem lameContinuedFractionRight_A0_natCast_eq (n : ℕ) (k H : ℝ) {p d : ℕ} (hp : p ≤ n / 2)
    (hd : n / 2 - p ≤ d) :
    lameContinuedFractionRight .A0 n k H p d =
      lameContinuedFractionRight .A0 n k H p (n / 2 - p) := by
  have key : ∀ j p : ℕ, p + j = n / 2 → ∀ d, j ≤ d →
      lameContinuedFractionRight .A0 n k H p d = lameContinuedFractionRight .A0 n k H p j := by
    intro j
    induction j with
    | zero =>
      intro p hp d _
      obtain rfl : p = n / 2 := by omega
      rcases d with _ | d
      · rfl
      · simp only [lameContinuedFractionRight, LameRecurrence.alpha_A0_mul_gamma_A0_natCast,
          zero_div]
    | succ j ih =>
      intro p hp d hd
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [lameContinuedFractionRight, lameContinuedFractionRight,
        ih (p + 1) (by omega) d (by omega)]
  exact key (n / 2 - p) p (by omega) d hd

/-- For a nonnegative integer `ν = n` and `p ≤ ⌊n/2⌋`, the truncations of the right side of
29.3.10 (type `A0`) converge to the left side exactly when the terminating value equals it. -/
theorem tendsto_lameContinuedFractionRight_A0_natCast_iff (n : ℕ) (k H : ℝ) {p : ℕ}
    (hp : p ≤ n / 2) :
    Tendsto (lameContinuedFractionRight .A0 n k H p) atTop
        (𝓝 (lameContinuedFractionLeft .A0 n k H p)) ↔
      lameContinuedFractionRight .A0 n k H p (n / 2 - p) =
        lameContinuedFractionLeft .A0 n k H p := by
  have hev : lameContinuedFractionRight .A0 n k H p =ᶠ[atTop]
      fun _ => lameContinuedFractionRight .A0 n k H p (n / 2 - p) := by
    filter_upwards [eventually_ge_atTop (n / 2 - p)] with d hd
    exact lameContinuedFractionRight_A0_natCast_eq n k H hp hd
  rw [tendsto_congr' hev, tendsto_const_nhds_iff]

/-- For a nonnegative integer `ν = n` and `k ≠ 0`, the coefficient `α_q` of the recurrence `A0`
(29.3.11) does not vanish for `q < ⌊n/2⌋`. -/
theorem LameRecurrence.alpha_A0_natCast_ne_zero {k : ℝ} (hk : k ≠ 0) {n q : ℕ}
    (hq : q < n / 2) : LameRecurrence.A0.alpha n k q ≠ 0 := by
  have hn : ((2 * q + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * q + 2 ≤ n)
  push_cast at hn
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  simp only [LameRecurrence.alpha]
  split_ifs with h0
  · exact mul_ne_zero (mul_ne_zero (by linarith) (by positivity)) hk2
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by positivity)) hk2) two_ne_zero

/-- For a nonnegative integer `ν = n` and `k ≠ 0`, the coefficient `γ_q` of the recurrence `A0`
(29.3.12) does not vanish for `1 ≤ q ≤ ⌊n/2⌋`. -/
theorem LameRecurrence.gamma_A0_natCast_ne_zero {k : ℝ} (hk : k ≠ 0) {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : q ≤ n / 2) : LameRecurrence.A0.gamma n k q ≠ 0 := by
  have hn : ((2 * q : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * q ≤ n)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  push_cast at hn
  simp only [LameRecurrence.gamma]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 hk))
    two_ne_zero

/-- The left side of 29.3.10 as a ratio: if `c₀ ≠ 0` and the rows `q < p` of the recurrence
give `α_q c_{q+1} = -L_q c_q` whenever `L_q c_q` is the left part of row `q`, then for `q ≤ p`,
`c_q ≠ 0` and `L_q c_q = (β_q - H) c_q + γ_q c_{q-1}` (the last term absent for `q = 0`). -/
theorem lameContinuedFractionLeft_mul_eq (r : LameRecurrence) (ν k H : ℝ) {p : ℕ} {c : ℕ → ℝ}
    (hden : ∀ q < p, lameContinuedFractionLeft r ν k H q ≠ 0) (hc0 : c 0 ≠ 0)
    (hrow : ∀ q < p, lameContinuedFractionLeft r ν k H q * c q =
        (r.beta ν k q - H) * c q + (if q = 0 then 0 else r.gamma ν k q * c (q - 1)) →
      r.alpha ν k q * c (q + 1) = -lameContinuedFractionLeft r ν k H q * c q) :
    ∀ q ≤ p, c q ≠ 0 ∧ lameContinuedFractionLeft r ν k H q * c q =
      (r.beta ν k q - H) * c q + (if q = 0 then 0 else r.gamma ν k q * c (q - 1)) := by
  intro q hq
  induction q with
  | zero => exact ⟨hc0, by simp [lameContinuedFractionLeft]⟩
  | succ q ih =>
    obtain ⟨hcq, hrel⟩ := ih (by omega)
    have hLq := hden q (by omega)
    have h := hrow q (by omega) hrel
    have hc1 : c (q + 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact mul_ne_zero hLq hcq (by linear_combination h)
    refine ⟨hc1, ?_⟩
    simp only [lameContinuedFractionLeft, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    field_simp
    linear_combination (-r.gamma ν k (q + 1)) * h

/-- For a nonnegative integer `ν = n`, `k ≠ 0` and `p ≤ ⌊n/2⌋`, the terminating equation 29.3.10
(type `A0`, depth `⌊n/2⌋ - p` on the right) holds exactly when the truncated recurrence has a
solution: a sequence `c` with `c₀ ≠ 0`, `c_{⌊n/2⌋+1} = 0` satisfying rows `0, …, ⌊n/2⌋`. The
denominators on both sides are assumed nonzero. -/
theorem lameContinuedFraction_A0_natCast_eq_iff (hk : k ≠ 0) {n p : ℕ} (hp : p ≤ n / 2)
    (H : ℝ) (hden : ∀ q < p, lameContinuedFractionLeft .A0 n k H q ≠ 0)
    (hright : ∀ q : ℕ, p < q → q ≤ n / 2 →
      LameRecurrence.A0.beta n k q - H -
        lameContinuedFractionRight .A0 n k H q (n / 2 - q) ≠ 0) :
    lameContinuedFractionRight .A0 n k H p (n / 2 - p) = lameContinuedFractionLeft .A0 n k H p ↔
      ∃ c : ℕ → ℝ, c 0 ≠ 0 ∧ c (n / 2 + 1) = 0 ∧ ∀ q ≤ n / 2,
        LameRecurrence.A0.alpha n k q * c (q + 1) + (LameRecurrence.A0.beta n k q - H) * c q +
          (if q = 0 then 0 else LameRecurrence.A0.gamma n k q * c (q - 1)) = 0 := by
  set Q := n / 2
  set α := LameRecurrence.A0.alpha n k
  set β := LameRecurrence.A0.beta n k
  set γ := LameRecurrence.A0.gamma n k
  set L := lameContinuedFractionLeft .A0 n k H
  set T : ℕ → ℝ := fun q => lameContinuedFractionRight .A0 n k H q (Q - q) with hTdef
  have hT : ∀ q < Q, T q = α q * γ (q + 1) / (β (q + 1) - H - T (q + 1)) := by
    intro q hq
    simp only [hTdef]
    rw [show Q - q = (Q - (q + 1)) + 1 by omega, lameContinuedFractionRight]
  have hTQ : T Q = 0 := by simp [hTdef, lameContinuedFractionRight]
  have hα : ∀ q < Q, α q ≠ 0 := fun q hq => LameRecurrence.alpha_A0_natCast_ne_zero hk hq
  have hE : ∀ q, p < q → q ≤ Q → β q - H - T q ≠ 0 := hright
  constructor
  · intro heq
    let c : ℕ → ℝ := fun q => Nat.rec (motive := fun _ => ℝ) 1 (fun q cq =>
      if q < p then -L q * cq / α q
      else if q < Q then -γ (q + 1) * cq / (β (q + 1) - H - T (q + 1)) else 0) q
    have hcs : ∀ q, c (q + 1) = if q < p then -L q * c q / α q
        else if q < Q then -γ (q + 1) * c q / (β (q + 1) - H - T (q + 1)) else 0 :=
      fun q => rfl
    have hcl : ∀ q < p, α q * c (q + 1) = -L q * c q := fun q hq => by
      rw [hcs, ite_eq_left hq]; field_simp [hα q (by omega)]
    have hrel : ∀ q ≤ p, c q ≠ 0 ∧
        L q * c q = (β q - H) * c q + (if q = 0 then 0 else γ q * c (q - 1)) :=
      lameContinuedFractionLeft_mul_eq .A0 n k H hden (c := c) one_ne_zero
        fun q hq _ => hcl q hq
    have hαT : ∀ q, p ≤ q → q ≤ Q → α q * c (q + 1) = -T q * c q := by
      intro q hpq hqQ
      rcases hqQ.lt_or_eq with hqQ | rfl
      · rw [hcs, ite_eq_right (by omega), ite_eq_left hqQ, hT q hqQ]
        field_simp [hE (q + 1) (by omega) hqQ]
      · rw [hcs, ite_eq_right (by omega), ite_eq_right (by omega), hTQ]; ring
    refine ⟨c, one_ne_zero, by rw [hcs, ite_eq_right (by omega), ite_eq_right (by omega)],
      fun q hq => ?_⟩
    rcases lt_trichotomy q p with hqp | rfl | hqp
    · rw [hcl q hqp]; linear_combination -(hrel q hqp.le).2
    · have heq' : T q = L q := heq
      rw [hαT q le_rfl hq]; linear_combination -(hrel q le_rfl).2 - c q * heq'
    · obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      have hcj : c (j + 1) = -γ (j + 1) * c j / (β (j + 1) - H - T (j + 1)) := by
        rw [hcs, ite_eq_right (by omega), ite_eq_left (by omega)]
      have hEj := hE (j + 1) hqp hq
      rw [hαT (j + 1) hqp.le hq, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      rw [hcj]
      field_simp
      ring
  · rintro ⟨c, hc0, hcQ, hrow⟩
    have hrel : ∀ q ≤ p, c q ≠ 0 ∧
        L q * c q = (β q - H) * c q + (if q = 0 then 0 else γ q * c (q - 1)) :=
      lameContinuedFractionLeft_mul_eq .A0 n k H hden (c := c) hc0
        fun q hq hr => by have := hrow q (by omega); linear_combination this + hr
    have hdown : ∀ j q, q + j = Q → p ≤ q → α q * c (q + 1) = -T q * c q := by
      intro j
      induction j with
      | zero =>
        intro q hq _
        obtain rfl : q = Q := by omega
        rw [hcQ, hTQ]; ring
      | succ j ih =>
        intro q hq hpq
        have h1 := ih (q + 1) (by omega) (by omega)
        have h2 := hrow (q + 1) (by omega)
        rw [ite_eq_right (Nat.succ_ne_zero q), Nat.add_sub_cancel] at h2
        have hEq := hE (q + 1) (by omega) (by omega)
        rw [hT q (by omega)]
        field_simp
        linear_combination α q * (h2 - h1)
    have h1 := hdown (Q - p) p (by omega) le_rfl
    have h2 := hrow p hp
    obtain ⟨hcp, h3⟩ := hrel p le_rfl
    refine mul_right_cancel₀ hcp ?_
    linear_combination h1 - h2 - h3

open Matrix in
/-- For a nonnegative integer `ν = n`, `k ≠ 0` and `p ≤ ⌊n/2⌋`, the terminating equation 29.3.10
(type `A0`) holds exactly when `H` is an eigenvalue of the `(⌊n/2⌋ + 1) × (⌊n/2⌋ + 1)`
tridiagonal matrix 29.15.2 of the recurrence `A0` at `ν = n`, i.e. a root of its characteristic
polynomial. The denominators on both sides are assumed nonzero. -/
theorem lameContinuedFraction_A0_natCast_eq_iff_charpoly (hk : k ≠ 0) {n p : ℕ}
    (hp : p ≤ n / 2) (H : ℝ) (hden : ∀ q < p, lameContinuedFractionLeft .A0 n k H q ≠ 0)
    (hright : ∀ q : ℕ, p < q → q ≤ n / 2 →
      LameRecurrence.A0.beta n k q - H -
        lameContinuedFractionRight .A0 n k H q (n / 2 - q) ≠ 0) :
    lameContinuedFractionRight .A0 n k H p (n / 2 - p) = lameContinuedFractionLeft .A0 n k H p ↔
      (lameMatrix .A0 n k (n / 2)).charpoly.eval H = 0 := by
  rw [lameContinuedFraction_A0_natCast_eq_iff hk hp H hden hright, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have hM : lameMatrix .A0 n k (n / 2) = tridiagMatrix (LameRecurrence.A0.alpha n k)
      (LameRecurrence.A0.beta n k) (LameRecurrence.A0.gamma n k) (n / 2) := rfl
  have hrowv : ∀ v : Fin (n / 2 + 1) → ℝ,
      (Matrix.scalar _ H - lameMatrix .A0 n k (n / 2)) *ᵥ v = 0 ↔ ∀ q, q < n / 2 + 1 →
        LameRecurrence.A0.alpha n k q * vecExtendZero v (q + 1) +
          (LameRecurrence.A0.beta n k q - H) * vecExtendZero v q +
          (if q = 0 then 0 else LameRecurrence.A0.gamma n k q * vecExtendZero v (q - 1)) = 0 := by
    intro v
    constructor
    · intro h q hq
      have := congrFun h ⟨q, hq⟩
      rw [Matrix.sub_mulVec, Pi.sub_apply, hM, tridiagMatrix_mulVec_apply] at this
      simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at this
      rw [show v ⟨q, hq⟩ = vecExtendZero v q by simp [vecExtendZero, hq]] at this
      linear_combination -this
    · intro h
      funext ⟨q, hq⟩
      rw [Matrix.sub_mulVec, Pi.sub_apply, hM, tridiagMatrix_mulVec_apply]
      simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
      rw [show v ⟨q, hq⟩ = vecExtendZero v q by simp [vecExtendZero, hq]]
      linear_combination -h q hq
  constructor
  · rintro ⟨c, hc0, hcQ, hrow⟩
    have hext : ∀ q, q ≤ n / 2 + 1 → vecExtendZero (fun i : Fin (n / 2 + 1) => c i) q = c q := by
      intro q hq
      by_cases h : q < n / 2 + 1
      · simp [vecExtendZero, h]
      · obtain rfl : q = n / 2 + 1 := by omega
        simp [vecExtendZero, hcQ]
    refine ⟨fun i => c i, fun h => hc0 (by simpa using congrFun h 0), ?_⟩
    refine (hrowv _).2 fun q hq => ?_
    have := hrow q (by omega)
    rw [hext q (by omega), hext (q + 1) (by omega)]
    rcases q with _ | q
    · simpa using this
    · rw [hext (q + 1 - 1) (by omega)]; exact this
  · rintro ⟨v, hv0, hv⟩
    have hrows := (hrowv v).1 hv
    refine ⟨vecExtendZero v, fun h0 => hv0 ?_, by simp [vecExtendZero],
      fun q hq => hrows q (by omega)⟩
    have hev : lameMatrix .A0 n k (n / 2) *ᵥ v = H • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]
      simp [Matrix.scalar_apply]
    refine eigenvector_eq_zero_of_head_eq_zero (fun i j hij => ?_) (fun i j hij => ?_) hev
      (by simpa [vecExtendZero] using h0)
    · simp only [lameMatrix_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [lameMatrix_apply, hij, ↓reduceIte]
      exact LameRecurrence.alpha_A0_natCast_ne_zero hk (by omega)

open Matrix in
/-- Two tridiagonal matrices with the same diagonal, nonvanishing superdiagonals and the same
products `a_p c_{p+1}` have the same characteristic polynomial (they are conjugate by a diagonal
matrix). -/
theorem charpoly_tridiagMatrix_eq {a b c a' c' : ℕ → ℝ} {N : ℕ} (ha : ∀ p < N, a p ≠ 0)
    (ha' : ∀ p < N, a' p ≠ 0) (hprod : ∀ p < N, a p * c (p + 1) = a' p * c' (p + 1)) :
    (tridiagMatrix a b c N).charpoly = (tridiagMatrix a' b c' N).charpoly := by
  set d : ℕ → ℝ := fun i => ∏ j ∈ Finset.range i, a' j / a j
  have hd0 : ∀ i ≤ N, d i ≠ 0 := fun i hi => Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (ha' j (by simp at hj; omega)) (ha j (by simp at hj; omega))
  have hds : ∀ i, d (i + 1) = d i * (a' i / a i) := fun i => Finset.prod_range_succ _ _
  have hM : tridiagMatrix a b c N = diagonal (fun i : Fin (N + 1) => d i) *
      tridiagMatrix a' b c' N * diagonal (fun i : Fin (N + 1) => (d i)⁻¹) := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, tridiagMatrix_apply]
    have hi := hd0 i (by omega)
    have hj := hd0 j (by omega)
    split_ifs with h1 h2 h3
    · rw [h1, hds]
      have := ha i (by omega)
      have := ha' i (by omega)
      field_simp
    · rw [Fin.ext h2]; field_simp
    · rw [← h3, hds]
      have := ha j (by omega)
      have := ha' j (by omega)
      have hp := hprod j (by omega)
      field_simp
      linear_combination hp
    · ring
  rw [hM, charpoly_mul_comm, ← mul_assoc, diagonal_mul_diagonal]
  congr 1
  convert one_mul _
  rw [← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (hd0 i (by omega))

open Matrix in
/-- The roots of the characteristic polynomial of the matrix 29.15.2 of type `t` and index `N`
are exactly the eigenvalues `H_m`, `m ≤ N`. -/
theorem lameMatrix_charpoly_eval_eq_zero_iff {k : ℝ} (hk0 : 0 < k) (t : LamePolynomialType)
    (N : ℕ) (H : ℝ) :
    (lameMatrix t.recurrence (t.order N) k N).charpoly.eval H = 0 ↔
      ∃ m ≤ N, H = lamePolynomialH t N m k := by
  set M := lameMatrix t.recurrence (t.order N) k N
  have hne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  set L := M.charpoly.roots.sort (· ≤ ·) with hL
  have hlen : L.length = N + 1 := by
    rw [hL, Multiset.length_sort]; exact (lamePolynomialH_strictMono' hk0 t N).1
  have hH : ∀ m (hm : m ≤ N), lamePolynomialH t N m k = L[m]'(by rw [hlen]; omega) :=
      fun m hm => by
    simp only [lamePolynomialH, lameMatrixEigenvalue]
    rw [← hL, List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots hne, ← Multiset.mem_sort (· ≤ ·), ← hL,
    List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, (hH i (by omega)).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by omega, (hH m hm).symm⟩

/-- For odd `ν = 2N + 1` and `k ≠ 0` the coefficient `α_q` of `C0` never vanishes. -/
theorem LameRecurrence.alpha_C0_natCast_odd_ne_zero {k : ℝ} (hk : k ≠ 0) (N q : ℕ) :
    LameRecurrence.C0.alpha ((2 * N + 1 : ℕ) : ℝ) k q ≠ 0 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hodd : ((2 * N + 1 : ℕ) : ℝ) - 2 * q ≠ 0 := by
    intro h
    have h' : ((2 * N + 1 : ℕ) : ℝ) = ((2 * q : ℕ) : ℝ) := by push_cast at h ⊢; linarith
    have := Nat.cast_injective h'
    omega
  simp only [LameRecurrence.alpha]
  split_ifs with h0
  · exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hk2
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero hodd (by positivity)) hk2) two_ne_zero

/-- The tridiagonal matrices of the recurrences `A0` and `C0` have the same characteristic
polynomial: equal diagonals and equal products `α_p γ_{p+1}`. -/
theorem lameMatrix_A0_charpoly_eq_C0 {k : ℝ} (hk : k ≠ 0) (N : ℕ) :
    (lameMatrix .A0 ((2 * N + 1 : ℕ) : ℝ) k N).charpoly =
      (lameMatrix .C0 ((2 * N + 1 : ℕ) : ℝ) k N).charpoly := by
  set ν : ℝ := ((2 * N + 1 : ℕ) : ℝ)
  rw [show lameMatrix .A0 ν k N = tridiagMatrix (LameRecurrence.A0.alpha ν k)
      (LameRecurrence.C0.beta ν k) (LameRecurrence.A0.gamma ν k) N from rfl,
    show lameMatrix .C0 ν k N = tridiagMatrix (LameRecurrence.C0.alpha ν k)
      (LameRecurrence.C0.beta ν k) (LameRecurrence.C0.gamma ν k) N from rfl]
  refine charpoly_tridiagMatrix_eq
    (fun p hp => LameRecurrence.alpha_A0_natCast_ne_zero hk (by omega))
    (fun p _ => LameRecurrence.alpha_C0_natCast_odd_ne_zero hk N p) fun p _ => ?_
  simp only [LameRecurrence.alpha, LameRecurrence.gamma]
  split_ifs with h <;> (try subst h) <;> push_cast <;> ring

/-- §29.3(iii), terminating case: if `ν = n` is a nonnegative integer and `2p ≤ n`, the right
side of 29.3.10 (type `A0`) terminates (its truncations are eventually constant), and the
solutions `H` of 29.3.10 are exactly the `2a^{2m}_n(k²) - n(n+1)k²` with `2m ≤ n`
on the domain where the left denominators and the right denominators through the
terminating index are nonzero. -/
@[dlmf 29.3.iii]
theorem Real.lameCF_A0_terminating (hk0 : 0 < k) (hk1 : k < 1) {n p : ℕ} (hp : 2 * p ≤ n)
    (H : ℝ) (hden : ∀ q < p, lameContinuedFractionLeft .A0 n k H q ≠ 0)
    (hright : ∀ q : ℕ, p < q → q ≤ n / 2 →
      LameRecurrence.A0.beta n k q - H -
        lameContinuedFractionRight .A0 n k H q (n / 2 - q) ≠ 0) :
    (∀ᶠ d in atTop, lameContinuedFractionRight .A0 n k H p d =
        lameContinuedFractionRight .A0 n k H p (n + 1)) ∧
      (Tendsto (lameContinuedFractionRight .A0 n k H p) atTop
          (𝓝 (lameContinuedFractionLeft .A0 n k H p)) ↔
        ∃ m : ℕ, 2 * m ≤ n ∧ H = 2 * Real.lameA n (2 * m) k - n * (n + 1) * k ^ 2) := by
  sorry

/-! ### Orthogonality (§29.3(vi)) -/

/-- Orthogonality of eigenfunctions of one boundary type for distinct indices. -/
theorem Real.lameEigenfunction_orthogonal (hk0 : 0 < k) (hk1 : k < 1)
    (odd0 oddK : Bool) {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEigenfunction ν k odd0 oddK i x * Real.lameEigenfunction ν k odd0 oddK j x = 0 := by
  have hi := (Real.isNormalizedLameEigenfunction_lameEigenfunction (ν := ν) hk0 hk1 odd0 oddK i).1
  have hj := (Real.isNormalizedLameEigenfunction_lameEigenfunction (ν := ν) hk0 hk1 odd0 oddK j).1
  have hne : Real.lameEigenvalue ν k odd0 oddK i ≠ Real.lameEigenvalue ν k odd0 oddK j :=
    fun he => hij ((Real.lameEigenvalue_spec (ν := ν) hk0 hk1 odd0 oddK).2.1.injective he)
  have hb := wronskian_eq_zero_of_lameBoundary hi.2.1 hj.2.1
  exact integral_mul_eq_zero_of_isLameSolution hne hi.1 hj.1 hb.1 hb.2

/-- Orthogonality 29.3.19, first line: `∫₀^K Ec^{2m}_ν Ec^{2p}_ν dx = 0` for `m ≠ p`. -/
@[dlmf 29.3.E19]
theorem Real.lameEc_even_orthogonal (hk0 : 0 < k) (hk1 : k < 1) {m p : ℕ}
    (hmp : m ≠ p) :
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEc ν (2 * m) x k * Real.lameEc ν (2 * p) x k = 0 := by
  have := Real.lameEigenfunction_orthogonal (ν := ν) hk0 hk1 false false hmp
  simpa [Real.lameEc, Nat.bodd_mul] using this

/-- Orthogonality 29.3.19, second line: `∫₀^K Ec^{2m+1}_ν Ec^{2p+1}_ν dx = 0` for `m ≠ p`. -/
@[dlmf 29.3.E19]
theorem Real.lameEc_odd_orthogonal (hk0 : 0 < k) (hk1 : k < 1) {m p : ℕ}
    (hmp : m ≠ p) :
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEc ν (2 * m + 1) x k * Real.lameEc ν (2 * p + 1) x k = 0 := by
  have := Real.lameEigenfunction_orthogonal (ν := ν) hk0 hk1 true false hmp
  simpa [Real.lameEc, Nat.bodd_mul, Nat.bodd_add, Nat.mul_add_div] using this

/-- Orthogonality 29.3.19, third line: `∫₀^K Es^{2m+1}_ν Es^{2p+1}_ν dx = 0` for `m ≠ p`. -/
@[dlmf 29.3.E19]
theorem Real.lameEs_odd_orthogonal (hk0 : 0 < k) (hk1 : k < 1) {m p : ℕ}
    (hmp : m ≠ p) :
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 1) x k * Real.lameEs ν (2 * p + 1) x k = 0 := by
  have := Real.lameEigenfunction_orthogonal (ν := ν) hk0 hk1 false true hmp
  simpa [Real.lameEs, Nat.bodd_mul, Nat.bodd_add] using this

/-- Orthogonality 29.3.19, fourth line: `∫₀^K Es^{2m+2}_ν Es^{2p+2}_ν dx = 0` for `m ≠ p`. -/
@[dlmf 29.3.E19]
theorem Real.lameEs_even_orthogonal (hk0 : 0 < k) (hk1 : k < 1) {m p : ℕ}
    (hmp : m ≠ p) :
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 2) x k * Real.lameEs ν (2 * p + 2) x k = 0 := by
  have := Real.lameEigenfunction_orthogonal (ν := ν) hk0 hk1 true true hmp
  have e : ∀ q : ℕ, (2 * q + 2 - 1) / 2 = q := fun q => by omega
  have e' : ∀ q : ℕ, (2 * q + 1) / 2 = q := fun q => by omega
  simpa [Real.lameEs, Nat.bodd_mul, Nat.bodd_add, e, e'] using this

/-! ### Stability (§29.9) -/

/-- §29.9, non-integer `ν`: Lamé's equation is unstable iff `h ≤ a^0_ν(k²)` or `h` lies in one
of the closed intervals with endpoints `a^m_ν(k²)`, `b^m_ν(k²)`, `m ≥ 1`. Admitted. -/
@[dlmf 29.9]
theorem Real.not_isLameStable_iff (hν : -1 / 2 ≤ ν) (hνZ : ∀ j : ℤ, ν ≠ j) (hk0 : 0 < k)
    (hk1 : k < 1) (h : ℝ) :
    ¬Real.IsLameStable h ν k ↔ h ≤ Real.lameA ν 0 k ∨
      ∃ m : ℕ, 1 ≤ m ∧ h ∈ Set.uIcc (Real.lameA ν m k) (Real.lameB ν m k) := by
  sorry

/-- §29.9, nonnegative integer `ν = n`: Lamé's equation is unstable iff `h ≤ a^0_n(k²)` or
`h ∈ [b^m_n(k²), a^m_n(k²)]` for some `m = 1, …, n`. Admitted. -/
@[dlmf 29.9]
theorem Real.not_isLameStable_iff_nat (hk0 : 0 < k) (hk1 : k < 1) (n : ℕ) (h : ℝ) :
    ¬Real.IsLameStable h n k ↔ h ≤ Real.lameA n 0 k ∨
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ h ∈ Set.Icc (Real.lameB n m k) (Real.lameA n m k) := by
  sorry

end DLMF.Lame
