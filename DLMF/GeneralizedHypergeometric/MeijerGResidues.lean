/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.MeijerGContourAgreement
public import TauCeti.Analysis.Contour.Residue.Basic
import DLMF.Gamma.RecipGammaDeriv
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds
import DLMFMathlib.Analysis.Complex.IntegerTranslateCircles
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Contour.Residue.Theorem
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Contour.Cycle.Circle

/-!
# Bottom residues of the Meijer G function

DLMF 16.17.2 closes the contour to the right and sums the poles from the
numerator bottom parameters. The lower hypergeometric coefficients are
regularized so that zeros of the reciprocal Gamma factors are retained. For equal
upper and lower counts, fixed-radius circles give absolute convergence of the
residue series, including shared poles.
-/

public noncomputable section

open Complex Filter Set TauCeti.Contour
open scoped Real Topology Nat ENNReal

namespace DLMF.Hypergeometric

/-- Integer parity exponent; natural subtraction would change the Meijer normalization. -/
@[expose]
def meijerParity (P : MeijerGParameters) : ℂ := (-1:ℂ)^((P.p:ℤ)-P.m-P.n)

/-- The simple numerator bottom poles needed for the individual residue expansion. -/
@[expose]
def MeijerGParameters.SimpleBottom (P : MeijerGParameters) : Prop :=
  ∀ j<P.m,∀ k<P.m,j≠k→∀ r : ℤ,P.b[j]!-P.b[k]!≠r

/-- Hypergeometric upper parameters in the residue at the kth numerator bottom pole. -/
@[expose]
def meijerResidueUpper (P : MeijerGParameters) (k : ℕ) : Multiset ℂ :=
  ((P.a.map fun a => 1+P.b[k]!-a) : Multiset ℂ)

/-- Lower parameters omit exactly the kth entry, preserving repeated other entries. -/
@[expose]
def meijerResidueLower (P : MeijerGParameters) (k : ℕ) : Multiset ℂ :=
  (((P.b.eraseIdx k).map fun b => 1+P.b[k]!-b) : Multiset ℂ)

/-- The source A_{p,q,k}^{m,n}, with indices starting at zero. It is used only for k<m≤q. -/
@[expose,
  dlmf 16.17.E3]
def meijerResidueCoeff (P : MeijerGParameters) (k : ℕ) (w : ℂ) : ℂ :=
  (((P.b.take P.m).eraseIdx k).map fun b => Gamma (b-P.b[k]!)).prod*
  ((P.a.take P.n).map fun a => Gamma (1+P.b[k]!-a)).prod*Complex.exp (P.b[k]!*w)*
  ((P.b.drop P.m).map fun b => (Gamma (1+P.b[k]!-b))⁻¹).prod*
  ((P.a.drop P.n).map fun a => (Gamma (a-P.b[k]!))⁻¹).prod

/-- The residue coefficient after regularization of the pF(q-1) factor. Denominator Gamma
zeros are cancelled analytically before evaluation, including exceptional lower parameters. -/
@[expose]
def meijerResidueRegularCoeff (P : MeijerGParameters) (k : ℕ) (w : ℂ) : ℂ :=
  (((P.b.take P.m).eraseIdx k).map fun b => Gamma (b-P.b[k]!)).prod*
  ((P.a.take P.n).map fun a => Gamma (1+P.b[k]!-a)).prod*Complex.exp (P.b[k]!*w)*
  (((P.b.take P.m).eraseIdx k).map fun b => Gamma (1+P.b[k]!-b)).prod*
  ((P.a.drop P.n).map fun a => (Gamma (a-P.b[k]!))⁻¹).prod

/-- Actual hypergeometric-series region for the residue expansion; continuations follow below. -/
@[expose]
def MeijerResidueRegion (P : MeijerGParameters) (w : ℂ) : Prop :=
  P.p<P.q ∨ (P.p=P.q ∧ 1≤P.p ∧ w.re<0)

/-- The finite sum of regularized residue contributions. -/
@[expose]
def meijerResidueExpansionLog (P : MeijerGParameters) (w : ℂ) : ℂ :=
  ∑ k∈Finset.range P.m,meijerResidueRegularCoeff P k w*
    regularizedGeneralizedHypergeometric (meijerResidueUpper P k) (meijerResidueLower P k)
        (meijerParity P*Complex.exp w)

/-- Validity ensures the lower numerator block has length m. -/
private theorem bottom_take_length {P : MeijerGParameters} (hP : P.Valid) :
    (P.b.take P.m).length = P.m := by
  rw [List.length_take, min_eq_left (show P.m ≤ P.b.length from hP.1)]

/-- Indexing the lower numerator block recovers the original lower parameter. -/
private theorem getElem_take_bottom_eq (P : MeijerGParameters) {j : ℕ}
    (hj : j < (P.b.take P.m).length) : (P.b.take P.m)[j] = P.b[j]! := by
  rw [List.getElem_take, getElem!_pos]

/-- Nonresonance gives distinct poles for distinct right pole indices. -/
private theorem injective_rightPole {P : MeijerGParameters} (hs : P.SimpleBottom) :
    Function.Injective (fun i : Fin P.m × ℕ => P.b[i.1.val]! + i.2) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  change P.b[i.val]! + (k : ℂ) = P.b[j.val]! + (l : ℂ) at h
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl (Nat.cast_inj.mp (add_left_cancel h))
  · exact (hs i.val i.isLt j.val j.isLt (fun h' => hij (Fin.ext h')) ((l : ℤ) - k)
      (by push_cast; linear_combination h)).elim

/-- Simple lower poles exclude repetitions in the lower numerator block. -/
private theorem bottom_take_nodup {P : MeijerGParameters} (hP : P.Valid) (hs : P.SimpleBottom) :
    (P.b.take P.m).Nodup := by
  refine List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj he => ?_
  rw [getElem_take_bottom_eq P hi, getElem_take_bottom_eq P hj] at he
  rw [bottom_take_length hP] at hi hj
  by_contra hn
  exact hs i hi j hj hn 0 (by rw [he, sub_self, Int.cast_zero])

/-- After deleting a lower parameter the remaining numerator differences are nonintegral. -/
private theorem bottom_eraseIdx_noninteger {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom) (j : Fin P.m) {b : ℂ}
    (hb : b ∈ (P.b.take P.m).eraseIdx j.val) (k : ℤ) : b - P.b[j.val]! ≠ k := by
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  have hperm := List.getElem_cons_eraseIdx_perm hj
  have hnodup := hperm.nodup_iff.mpr (bottom_take_nodup hP hs)
  have hne : b ≠ P.b[j.val]! := by
    rw [← getElem_take_bottom_eq P hj]
    exact fun h => (List.nodup_cons.mp hnodup).1 (h ▸ hb)
  obtain ⟨i, rfl⟩ := (P.mem_take_bottom_iff hP).mp
    ((List.eraseIdx_sublist _ _).subset hb)
  exact hs i.val i.isLt j.val j.isLt (fun h => hne (by rw [h])) k

/-- Removal of one numerator Gamma factor from the lower parameter list. -/
private def eraseNumeratorBottom (P : MeijerGParameters) (j : Fin P.m) : MeijerGParameters :=
  {P with b := P.b.eraseIdx j.val, m := P.m - 1}

/-- Deletion splits into the shortened numerator and unchanged denominator blocks. -/
private theorem eraseIdx_bottom_eq {P : MeijerGParameters} (hP : P.Valid) (j : Fin P.m) :
    P.b.eraseIdx j.val = (P.b.take P.m).eraseIdx j.val ++ P.b.drop P.m := by
  nth_rewrite 1 [← List.take_append_drop P.m P.b]
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  exact List.eraseIdx_append_of_lt_length hj _

/-- Erasing a numerator parameter leaves all lower denominator parameters unchanged. -/
private theorem eraseNumeratorBottom_blocks {P : MeijerGParameters} (hP : P.Valid) (j : Fin P.m) :
    let Q := eraseNumeratorBottom P j
    Q.b.take Q.m = (P.b.take P.m).eraseIdx j.val ∧ Q.b.drop Q.m = P.b.drop P.m := by
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  have hlen : ((P.b.take P.m).eraseIdx j.val).length = P.m - 1 := by
    rw [List.length_eraseIdx_of_lt hj, bottom_take_length hP]
  dsimp only [eraseNumeratorBottom]
  rw [eraseIdx_bottom_eq hP j, ← hlen, List.take_append_length, List.drop_append_length]
  exact ⟨rfl, rfl⟩

/-- Removing a numerator pole family enlarges the regular domain. -/
private theorem mem_poleDomain_eraseNumeratorBottom {P : MeijerGParameters}
    (hP : P.Valid) (hs : P.SimpleBottom) (j : Fin P.m) (n : ℕ) :
    P.b[j.val]! + (n : ℂ) ∈ (eraseNumeratorBottom P j).poleDomain := by
  refine ⟨?_, ?_⟩
  · rw [(eraseNumeratorBottom_blocks hP j).1]
    intro b hb k h
    exact bottom_eraseIdx_noninteger hP hs j hb ((n : ℤ) - k) (by push_cast; linear_combination -h)
  · intro a ha k h
    have hb := (P.mem_take_bottom_iff hP).mpr ⟨j, rfl⟩
    exact hP.2.2 a ha _ hb (n + k) (by push_cast; linear_combination -h)

/-- The original kernel factors through the kernel with one lower parameter deleted. -/
private theorem meijerGKernelLog_eq_eraseNumeratorBottom {P : MeijerGParameters}
    (hP : P.Valid) (j : Fin P.m) (w z : ℂ) :
    meijerGKernelLog P w z = Gamma (P.b[j.val]! - z) *
      meijerGKernelLog (eraseNumeratorBottom P j) w z := by
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  have hprod := ((List.getElem_cons_eraseIdx_perm hj).map (fun b => Gamma (b - z))).prod_eq
  rw [List.map_cons, List.prod_cons, getElem_take_bottom_eq P hj] at hprod
  have hblocks := eraseNumeratorBottom_blocks hP j
  rw [meijerGKernelLog, meijerGKernelLog, hblocks.1, hblocks.2, ← hprod]
  dsimp only [eraseNumeratorBottom]
  ring

/-- Signed factorial coefficient times the reduced kernel at a right pole. -/
private def bottomPoleContribution (P : MeijerGParameters) (w : ℂ) (i : Fin P.m × ℕ) : ℂ :=
  (-1 : ℂ) ^ i.2 / i.2.factorial *
    meijerGKernelLog (eraseNumeratorBottom P i.1) w (P.b[i.1.val]! + i.2)

/-- Near a lower pole the singular Gamma factor splits into a simple pole and analytic factor. -/
private theorem exists_bottom_regular_factor (b : ℂ) (n : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (b + n) ∧
      G (b + n) = -(((-1 : ℂ) ^ n) / n.factorial) ∧
      ∀ z ≠ b + (n : ℂ), Gamma (b - z) = (z - (b + n))⁻¹ * G z := by
  obtain ⟨G, hG, h₀, hg⟩ := DLMF.Gamma.exists_Gamma_neg_regular_factor_nat n
  have he : b + (n : ℂ) - b = n := by ring
  refine ⟨fun z => G (z - b), ?_, by simpa only [he] using h₀, fun z hz => ?_⟩
  · have H : AnalyticAt ℂ (fun z : ℂ => z - b) (b + (n : ℂ)) :=
      analyticAt_id.sub analyticAt_const
    have hG' : AnalyticAt ℂ G ((fun z : ℂ => z - b) (b + (n : ℂ))) := by
      simpa only [he] using hG
    exact hG'.comp (f := fun z : ℂ => z - b) H
  · have hne : z - b ≠ (n : ℂ) := fun h => hz (by linear_combination h)
    simpa only [neg_sub, sub_sub] using hg (z - b) hne

/-- A sufficiently small punctured disk about a simple lower pole avoids the remaining poles. -/
private theorem mem_poleDomain_of_mem_closedBall_bottom {P : MeijerGParameters} {j : Fin P.m}
    (hP : P.Valid) (n : ℕ) {r : ℝ} (hr : r < 1)
    (hball : Metric.closedBall (P.b[j.val]! + (n : ℂ)) r ⊆
      (eraseNumeratorBottom P j).poleDomain) {z : ℂ}
    (hz : z ∈ Metric.closedBall (P.b[j.val]! + (n : ℂ)) r) (hne : z ≠ P.b[j.val]! + (n : ℂ)) :
    z ∈ P.poleDomain := by
  have h := hball hz
  refine ⟨?_, h.2⟩
  intro b hb k e
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  have hperm := List.getElem_cons_eraseIdx_perm hj
  rw [← hperm.mem_iff, List.mem_cons, getElem_take_bottom_eq P hj] at hb
  rcases hb with rfl | hb
  · have hk : k ≠ n := fun he => hne (by rwa [← he])
    have hd := DLMF.Gamma.one_le_dist_natCast_of_ne hk
    have hd' := Metric.mem_closedBall.mp hz
    rw [e, dist_add_left] at hd'
    exact (not_le_of_gt hr) (hd.trans hd')
  · rw [← (eraseNumeratorBottom_blocks hP j).1] at hb
    exact h.1 b hb k e

/-- A small circle isolates the chosen lower pole and recovers its signed contribution. -/
private theorem exists_bottomResidueCircle {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom) (w : ℂ) (i : Fin P.m × ℕ) :
    ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ q ∉ P.poleDomain, Cycle.windingNumber q K =
        if q = P.b[i.1.val]! + i.2 then 1 else 0) ∧
      Cycle.integral (meijerGKernelLog P w) K =
        -(2 * (π : ℂ) * I) * bottomPoleContribution P w i := by
  classical
  obtain ⟨j, n⟩ := i
  let p := P.b[j.val]! + (n : ℂ)
  let Q := eraseNumeratorBottom P j
  obtain ⟨G, hG, hp, hGoff⟩ := exists_bottom_regular_factor P.b[j.val]! n
  have hNear : ∀ᶠ z in 𝓝 p, z ∈ Q.poleDomain ∧ AnalyticAt ℂ G z := by
    filter_upwards [Q.isOpen_poleDomain.mem_nhds (mem_poleDomain_eraseNumeratorBottom hP hs j n),
      hG.eventually_analyticAt] with z hz hA
    exact ⟨hz, hA⟩
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hBall {z : ℂ} (hz : z ∈ Metric.closedBall p r) : z ∈ Q.poleDomain ∧ AnalyticAt ℂ G z :=
    hB (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrε))
  have hD {z : ℂ} (hz : z ∈ Metric.closedBall p r) (hne : z ≠ p) : z ∈ P.poleDomain :=
    mem_poleDomain_of_mem_closedBall_bottom hP n hr1 (fun _ hz => (hBall hz).1) hz hne
  have hne {z : ℂ} (hz : z ∈ Metric.sphere p r) : z ≠ p := fun h =>
    hr.ne' (by simpa only [h, dist_self] using (Metric.mem_sphere.mp hz).symm)
  refine ⟨circleCycle p r, ?_, ?_, ?_⟩
  · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    exact fun z hz => hD (Metric.sphere_subset_closedBall hz) (hne hz)
  · intro z hz
    by_cases h : z = p
    · rw [ite_eq_left h, h]
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by rwa [dist_self])
    · rw [ite_eq_right h]
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
        (lt_of_not_ge fun H => hz (hD (Metric.mem_closedBall.mpr H) h))
  · have hd : DifferentiableOn ℂ (fun z => G z * meijerGKernelLog Q w z) (Metric.closedBall p r) :=
      fun z hz => ((hBall hz).2.differentiableAt.differentiableWithinAt).mul
        ((differentiableOn_meijerGKernelLog Q w z (hBall hz).1).mono fun _ hz' => (hBall hz').1)
    have he : EqOn (meijerGKernelLog P w)
        (fun z => (1 / (z - p) ^ (0 + 1 : ℕ)) • (G z * meijerGKernelLog Q w z))
        (Metric.sphere p r) := by
      intro z hz
      rw [meijerGKernelLog_eq_eraseNumeratorBottom hP j, hGoff z (hne hz)]
      simp only [zero_add, pow_one, smul_eq_mul, one_div, mul_assoc, p, Q]
    rw [Cycle.integral_circleCycle, circleIntegral.integral_congr hr.le he,
      hd.circleIntegral_one_div_sub_center_pow_smul hr 0, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, smul_eq_mul]
    change (2 * (π : ℂ) * I) * (G (P.b[j.val]! + n) * meijerGKernelLog Q w p) = _
    rw [hp, bottomPoleContribution]
    ring

/-- Subtracting an integer from the sine argument in units of π contributes alternating parity. -/
private theorem sin_pi_mul_sub_nat (z : ℂ) (k : ℕ) :
    sin ((π : ℂ) * (z - k)) = (-1 : ℂ) ^ k * sin ((π : ℂ) * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (π : ℂ) * (z - (k + 1)) = π * (z - k) - π by ring,
      sin_sub_pi, ih, pow_succ]
    ring

/-- Reflection rewrites the downward Gamma shift of a noninteger by an upward reciprocal Gamma
shift. -/
private theorem Gamma_sub_nat_of_noninteger {z : ℂ} (hz : ∀ r : ℤ, z ≠ r) (k : ℕ) :
    Gamma (z - k) = (-1 : ℂ) ^ k * Gamma z * Gamma (1 - z) * (Gamma (1 - z + k))⁻¹ := by
  have hΓ : Gamma (1 - z + k) ≠ 0 := Gamma_ne_zero fun n h =>
    hz ((n : ℤ) + k + 1) (by push_cast; linear_combination -h)
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hΓ).mpr
  rw [show 1 - z + (k : ℂ) = 1 - (z - k) by ring, Gamma_mul_Gamma_one_sub,
    sin_pi_mul_sub_nat, mul_assoc, Gamma_mul_Gamma_one_sub]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_neg_one]
  ring

/-- Shifting a reciprocal Gamma factor backward by a natural number uses the reflected rising
factorial. The identity also holds at the zeros of reciprocal Gamma. -/
theorem inv_Gamma_sub_nat (z : ℂ) (k : ℕ) :
    (Gamma (z - k))⁻¹ = (-1 : ℂ) ^ k * pochhammer (1 - z) k * (Gamma z)⁻¹ := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    have he := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z - (k + 1 : ℕ))
    rw [show z - ((k + 1 : ℕ) : ℂ) + 1 = z - k by push_cast; ring, ih] at he
    rw [he, pow_succ, pochhammer_succ]
    push_cast
    ring

/-- At a regular parameter, the Gamma shift multiplies by the rising factorial. -/
theorem Gamma_add_nat_eq_mul_pochhammer {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ))
    (k : ℕ) : Gamma (z + k) = Gamma z * pochhammer z k := by
  exact ((div_eq_iff (Gamma_ne_zero hz)).mp (Gamma_add_nat_div_Gamma_eq (n := k) z hz)).trans
    (mul_comm _ _)

/-- Reflection converts the remaining lower numerator factors into reciprocal Gamma products. -/
private theorem prod_bottom_numerator_Gamma {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom) (j : Fin P.m) (k : ℕ) :
    let L := (P.b.take P.m).eraseIdx j.val
    let b₀ := P.b[j.val]!
    (L.map fun b => Gamma (b - (b₀ + k))).prod =
      ((-1 : ℂ) ^ k) ^ (P.m - 1) * (L.map fun b => Gamma (b - b₀)).prod *
        (L.map fun b => Gamma (1 + b₀ - b)).prod *
          (L.map fun b => (Gamma (1 + b₀ - b + k))⁻¹).prod := by
  have hj : j.val < (P.b.take P.m).length := by simpa only [bottom_take_length hP] using j.isLt
  dsimp only
  rw [List.map_congr_left (g := fun b =>
    (-1 : ℂ) ^ k * Gamma (b - P.b[j.val]!) * Gamma (1 + P.b[j.val]! - b) *
      (Gamma (1 + P.b[j.val]! - b + k))⁻¹) (fun b hb => ?_)]
  · simp only [List.prod_map_mul, List.map_const', List.prod_replicate,
      List.length_eraseIdx_of_lt hj, bottom_take_length hP]
  · rw [← sub_sub, Gamma_sub_nat_of_noninteger (bottom_eraseIdx_noninteger hP hs j hb),
      show 1 - (b - P.b[j.val]!) = 1 + P.b[j.val]! - b by ring]

/-- Upper numerator shifts introduce a product of rising factorials. -/
private theorem prod_upper_numerator_Gamma {P : MeijerGParameters} (hP : P.Valid)
    (j : Fin P.m) (k : ℕ) :
    let L := P.a.take P.n
    let b₀ := P.b[j.val]!
    (L.map fun a => Gamma (1 - a + (b₀ + k))).prod =
      (L.map fun a => Gamma (1 + b₀ - a)).prod *
        (L.map fun a => pochhammer (1 + b₀ - a) k).prod := by
  dsimp only
  rw [← List.prod_map_mul]
  apply congrArg List.prod
  refine List.map_congr_left fun a ha => ?_
  rw [show 1 - a + (P.b[j.val]! + k) = 1 + P.b[j.val]! - a + (k : ℂ) by ring]
  refine Gamma_add_nat_eq_mul_pochhammer (fun n he => ?_) k
  exact hP.2.2 a ha _ ((P.mem_take_bottom_iff hP).mpr ⟨j, rfl⟩) n (by linear_combination -he)

/-- The shifted upper reciprocal factors contribute rising factorials after reflection. -/
private theorem prod_upper_denominator_inv_Gamma (P : MeijerGParameters)
    (b₀ : ℂ) (k : ℕ) :
    let L := P.a.drop P.n
    (L.map fun a => (Gamma (a - (b₀ + k)))⁻¹).prod =
      ((-1 : ℂ) ^ k) ^ (P.p - P.n) * (L.map fun a => (Gamma (a - b₀))⁻¹).prod *
        (L.map fun a => pochhammer (1 + b₀ - a) k).prod := by
  dsimp only
  rw [List.map_congr_left (g := fun a => (-1 : ℂ) ^ k * (Gamma (a - b₀))⁻¹ *
    pochhammer (1 + b₀ - a) k) (fun a _ => ?_)]
  · simp only [List.prod_map_mul, List.map_const', List.prod_replicate, List.length_drop,
      MeijerGParameters.p]
  · rw [← sub_sub, inv_Gamma_sub_nat, show 1 - (a - b₀) = 1 + b₀ - a by ring]
    ring

/-- The parity factor combines the signs from reflection and the pole residue. -/
private theorem meijerParity_pow_eq {P : MeijerGParameters} (hP : P.Valid) (j : Fin P.m) (k : ℕ) :
    meijerParity P ^ k = ((-1 : ℂ) ^ k) ^ (P.m - 1) *
      ((-1 : ℂ) ^ k) ^ (P.p - P.n) * (-1 : ℂ) ^ k := by
  have h₁ := hP.2.1
  have h₂ := j.isLt
  have he : ((P.m - 1 + (P.p - P.n) + 1 : ℕ) : ℤ) = ((P.p : ℤ) - P.m - P.n) + 2 * P.m := by
    omega
  calc
    _ = ((-1 : ℂ) ^ ((P.m - 1 + (P.p - P.n) + 1 : ℕ) : ℤ)) ^ k := by
      rw [he, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, mul_one, meijerParity]
    _ = ((-1 : ℂ) ^ k) ^ (P.m - 1 + (P.p - P.n) + 1) := by
      rw [zpow_natCast, ← pow_mul, Nat.mul_comm, pow_mul]
    _ = _ := by rw [pow_add, pow_add, pow_one]

/-- Each simple right pole contributes a regularized hypergeometric series term. -/
private theorem bottomPoleContribution_eq {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom) (w : ℂ) (j : Fin P.m) (k : ℕ) :
    bottomPoleContribution P w (j, k) = meijerResidueRegularCoeff P j.val w *
      (regularizedHGFunCoeff (meijerResidueUpper P j.val) (meijerResidueLower P j.val) k *
        (meijerParity P * exp w) ^ k) := by
  have hblocks := eraseNumeratorBottom_blocks hP j
  simp only [bottomPoleContribution, meijerGKernelLog, hblocks.1, hblocks.2]
  dsimp only [eraseNumeratorBottom]
  rw [prod_bottom_numerator_Gamma hP hs j k, prod_upper_numerator_Gamma hP j k,
    prod_upper_denominator_inv_Gamma P P.b[j.val]! k]
  have he : exp ((P.b[j.val]! + k) * w) = exp (P.b[j.val]! * w) * exp w ^ k := by
    rw [add_mul, exp_add, exp_nat_mul]
  have hupper : P.a.map (fun a => pochhammer (1 + P.b[j.val]! - a) k) =
      (P.a.take P.n).map (fun a => pochhammer (1 + P.b[j.val]! - a) k) ++
        (P.a.drop P.n).map (fun a => pochhammer (1 + P.b[j.val]! - a) k) := by
    rw [← List.map_append, List.take_append_drop]
  simp only [he, meijerResidueRegularCoeff, regularizedHGFunCoeff, meijerResidueUpper,
    meijerResidueLower, eraseIdx_bottom_eq hP j, Multiset.map_coe, Multiset.prod_coe,
    List.map_map, List.map_append, Function.comp_def, List.prod_append, mul_pow,
    meijerParity_pow_eq hP j, hupper, div_eq_mul_inv, mul_inv_rev, List.prod_inv]
  have h : (List.map (fun b => (Gamma (1 - b + (P.b[j.val]! + k)))⁻¹) (P.b.drop P.m)).prod =
      (List.map (fun b => (Gamma (1 + P.b[j.val]! - b + k))⁻¹) (P.b.drop P.m)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro b _
    congr 2
    ring
  rw [h]
  ring

/-- The residue at any pole of the sole numerator bottom factor has the regularized
hypergeometric coefficient, even if the full right-residue series does not converge. -/
theorem exists_single_bottom_residue_circle {P : MeijerGParameters} (hP : P.Valid)
    (hm : P.m = 1) (w : ℂ) (k : ℕ) :
    ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ q ∉ P.poleDomain, Cycle.windingNumber q K = if q = P.b[0]! + k then 1 else 0) ∧
      Cycle.integral (meijerGKernelLog P w) K = -(2 * (π : ℂ) * I) *
        (meijerResidueRegularCoeff P 0 w *
          (regularizedHGFunCoeff (meijerResidueUpper P 0) (meijerResidueLower P 0) k *
            (meijerParity P * exp w) ^ k)) := by
  have hs : P.SimpleBottom := by
    intro j hj l hl hne
    exact False.elim (hne (by omega))
  let j : Fin P.m := ⟨0, by omega⟩
  obtain ⟨K, hK, hW, hI⟩ := exists_bottomResidueCircle hP hs w (j, k)
  exact ⟨K, hK, hW, (bottomPoleContribution_eq hP hs w j k) ▸ hI⟩

/-- The regularized residue series sums to the regularized generalized hypergeometric function. -/
private theorem hasSum_regularized_residue_series {P : MeijerGParameters} (hP : P.Valid)
    {w : ℂ} (hw : MeijerResidueRegion P w) (j : Fin P.m) :
    let A := meijerResidueUpper P j.val
    let B := meijerResidueLower P j.val
    let z := meijerParity P * exp w
    HasSum (fun k : ℕ => regularizedHGFunCoeff A B k * z ^ k)
      (regularizedGeneralizedHypergeometric A B z) := by
  let A := meijerResidueUpper P j.val
  let B := meijerResidueLower P j.val
  let z := meijerParity P * exp w
  change HasSum (fun k : ℕ => regularizedHGFunCoeff A B k * z ^ k)
    (regularizedGeneralizedHypergeometric A B z)
  have hA : A.card = P.p := by simp [A, meijerResidueUpper, MeijerGParameters.p]
  have hj : j.val < P.b.length := j.isLt.trans_le hP.1
  have hB : B.card + 1 = P.q := by
    simpa [B, meijerResidueLower, MeijerGParameters.q] using List.length_eraseIdx_add_one hj
  rcases hw with hpq | ⟨hpq, _, hw⟩
  · have h : A.card ≤ B.card := by omega
    rw [regularizedGeneralizedHypergeometric_of_card_ne (by omega : A.card ≠ B.card + 1)]
    simpa only [regularizedHGFun, regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (regularizedHGFunSeries A B).hasSum (x := z)
        (by simp [radius_regularizedHGFunSeries_eq_top h])
  · have h : A.card = B.card + 1 := by omega
    have hz : ‖z‖ < 1 := by
      simpa only [z, norm_mul, meijerParity, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_exp] using Real.exp_lt_one_iff.mpr hw
    rw [regularizedGeneralizedHypergeometric_eq_series hz]
    exact hasSum_regularizedHGFun_of_card_eq h hz

/-- Summing all simple lower-pole contributions yields the logarithmic residue expansion. -/
private theorem hasSum_bottomPoleContribution {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom) {w : ℂ} (hw : MeijerResidueRegion P w) :
    HasSum (bottomPoleContribution P w) (meijerResidueExpansionLog P w) := by
  let v (k : ℕ) := meijerResidueRegularCoeff P k w *
    regularizedGeneralizedHypergeometric (meijerResidueUpper P k) (meijerResidueLower P k)
      (meijerParity P * exp w)
  let F (j : Fin P.m) (n : ℕ) := bottomPoleContribution P w (j, n)
  let E (j : Fin P.m) : Fin P.m × ℕ → ℂ := Function.extend (Prod.mk j) (F j) 0
  have hInj (j : Fin P.m) : Function.Injective (Prod.mk j : ℕ → Fin P.m × ℕ) :=
    fun _ _ h => congrArg Prod.snd h
  have hE (j : Fin P.m) : HasSum (E j) (v j.val) :=
    (hasSum_extend_zero (hInj j)).mpr
      (((hasSum_regularized_residue_series hP hw j).mul_left _).congr_fun
        (bottomPoleContribution_eq hP hs w j))
  rw [meijerResidueExpansionLog, ← Fin.sum_univ_eq_sum_range v]
  refine (hasSum_sum (s := Finset.univ) fun j _ => hE j).congr_fun fun i => ?_
  rw [Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _) (fun j _ hj => ?_)]
  · exact ((hInj i.1).extend_apply (F i.1) 0 i.2).symm
  · exact Function.extend_apply' (f := Prod.mk j) (F j) (fun _ => 0) i
      (fun ⟨_, h⟩ => hj (congrArg Prod.fst h))

/-- The full simple-bottom-pole formula, including exceptional nonnumerator lower parameters. -/
@[dlmf 16.17.E2]
theorem meijerG_regularized_residue_expansion {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom)
    {w : ℂ} (hw : MeijerResidueRegion P w) : meijerGLog P w=meijerResidueExpansionLog P w := by
  obtain ⟨L, hkind, hL⟩ := meijerG_contour_exists P hP .rightLoop
  have hw' : MeijerGContourRegion P L.kind w := hkind.symm ▸ hw
  have hI := meijerG_integral_eq_of_right_residue_sum hL hkind hw' (injective_rightPole hs)
    (hasSum_bottomPoleContribution hP hs hw) (exists_bottomResidueCircle hP hs w)
  have hValue : MeijerGHasValueLog P w ((2 * (π : ℂ) * I)⁻¹ *
      ∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) :=
    ⟨L, hL, hw', integrable_meijerG_contour hL hw', rfl⟩
  rw [meijerGLog_eq_of_value hValue, hI, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- A generic perturbation splits all bottom-parameter integer collisions. -/
@[expose]
def meijerSplitBottom (P : MeijerGParameters) (t : ℂ) : MeijerGParameters :=
  {P with b:=(P.b.zipIdx.map (fun p => p.1+(p.2:ℂ)*t))}

/-- Splitting the lower parameters preserves their count. -/
private theorem meijerSplitBottom_q (P : MeijerGParameters) (t : ℂ) :
    (meijerSplitBottom P t).q = P.q := by
  simp [meijerSplitBottom, MeijerGParameters.q]

/-- The split shifts each lower parameter by its index times the perturbation. -/
private theorem getElem!_meijerSplitBottom_b (P : MeijerGParameters) (t : ℂ) {j : ℕ}
    (hj : j < P.q) : (meijerSplitBottom P t).b[j]! = P.b[j]! + (j : ℂ) * t := by
  have ht : j < (meijerSplitBottom P t).b.length := by
    change j < (meijerSplitBottom P t).q
    rwa [meijerSplitBottom_q]
  rw [getElem!_pos (meijerSplitBottom P t).b j ht, getElem!_pos P.b j hj]
  simp [meijerSplitBottom, List.getElem_zipIdx]
  rfl

/-- A nonconstant affine complex path avoids the integers near a punctured parameter point. -/
theorem eventually_affine_not_integer {c d : ℂ} (hd : d ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k : ℤ, c + d * t ≠ k := by
  let f (t : ℂ) := c + d * t
  have hC : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hf₀ : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hC.continuousAt.continuousWithinAt
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 c) := by
    simpa only [f, mul_zero, add_zero] using hf₀
  by_cases h : c ∈ range ((↑) : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := h
    let S := ((↑) : ℤ → ℂ) '' ({k}ᶜ : Set ℤ)
    have hS : IsClosed S := isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
    have hk : (k : ℂ) ∉ S := by
      rintro ⟨l, hl, hkl⟩
      exact hl (mem_singleton_iff.mpr (Int.cast_inj.mp hkl))
    filter_upwards [hf.eventually (hS.isOpen_compl.mem_nhds hk),
      self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))] with t ht ht₀ l hl
    have hlk : l = k := by
      by_contra hne
      exact ht ⟨l, hne, hl.symm⟩
    subst l
    have hmul : d * t = 0 := by linear_combination hl
    exact ht₀ (mem_singleton_iff.mpr ((mul_eq_zero.mp hmul).resolve_left hd))
  · filter_upwards [hf.eventually (isClosed_range_intCast.isOpen_compl.mem_nhds h)] with t ht k hk
    exact ht ⟨k, hk.symm⟩

/-- Small punctured perturbations separate the lower numerator poles. -/
private theorem eventually_simpleBottom_split {P : MeijerGParameters} (hP : P.Valid) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, (meijerSplitBottom P t).SimpleBottom := by
  have h (i j : Fin P.m) : ∀ᶠ t : ℂ in 𝓝[≠] 0, i ≠ j →
      ∀ k : ℤ, (meijerSplitBottom P t).b[i.val]! - (meijerSplitBottom P t).b[j.val]! ≠ k := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h _ => False.elim (h hij)
    · have hcast : (i.val : ℂ) - (j.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (Fin.ext (Nat.cast_inj.mp h)))
      filter_upwards [eventually_affine_not_integer (c := P.b[i.val]! - P.b[j.val]!) hcast]
        with t ht _ k
      rw [getElem!_meijerSplitBottom_b P t (i.isLt.trans_le hP.1),
        getElem!_meijerSplitBottom_b P t (j.isLt.trans_le hP.1)]
      convert ht k using 1
      ring
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with t ht
  exact fun i hi j hj hij => ht ⟨i, hi⟩ ⟨j, hj⟩ (fun H => hij (congrArg Fin.val H))

/-- Coordinate vectors for the perturbation that splits lower poles. -/
private def splitBottomCoordinates (P : MeijerGParameters) (t : ℂ) : P.Coordinates :=
  (fun i : Fin P.p => P.a[i.val], fun j : Fin P.q => P.b[j.val] + (j.val : ℂ) * t)

/-- The split coordinate vectors depend continuously on the perturbation. -/
private theorem continuous_splitBottomCoordinates (P : MeijerGParameters) :
    Continuous (splitBottomCoordinates P) := by
  refine continuous_const.prodMk (continuous_pi fun j => ?_)
  exact continuous_const.add (continuous_const.mul continuous_id)

/-- Replacing coordinates by the split vectors gives the perturbed parameter data. -/
private theorem withCoordinates_splitBottom_eq (P : MeijerGParameters) (t : ℂ) :
    withCoordinates P (splitBottomCoordinates P t).1 (splitBottomCoordinates P t).2 =
      meijerSplitBottom P t := by
  have hA : List.ofFn (splitBottomCoordinates P t).1 = P.a := List.ofFn_getElem
  have hB : List.ofFn (splitBottomCoordinates P t).2 = (meijerSplitBottom P t).b := by
    apply List.ext_getElem
    · simp [meijerSplitBottom, MeijerGParameters.q]
    · intro j h₁ h₂
      simp [splitBottomCoordinates, meijerSplitBottom, List.getElem_zipIdx]
  rw [withCoordinates, hA, hB]
  rfl

/-- At zero perturbation the original parameters are unchanged. -/
private theorem meijerSplitBottom_zero (P : MeijerGParameters) : meijerSplitBottom P 0 = P := by
  rw [← withCoordinates_splitBottom_eq, withCoordinates]
  have hA : List.ofFn (splitBottomCoordinates P 0).1 = P.a := List.ofFn_getElem
  have hB : List.ofFn (splitBottomCoordinates P 0).2 = P.b := by
    apply List.ext_getElem
    · simp [MeijerGParameters.q]
    · intro j h₁ h₂
      simp [splitBottomCoordinates]
  rw [hA, hB]

/-- Integer bottom-pole collisions are combined before taking the parameter limit. -/
@[dlmf 16.17.E2]
theorem meijerG_coalescing_residue_limit {P : MeijerGParameters} (hP : P.Valid) {w : ℂ}
    (hw : MeijerResidueRegion P w) :
    Tendsto (fun t : ℂ => meijerResidueExpansionLog (meijerSplitBottom P t) w)
      (𝓝[≠] 0) (𝓝 (meijerGLog P w)) := by
  obtain ⟨L, hkind, hL⟩ := meijerG_contour_exists P hP .rightLoop
  have hw' : MeijerGContourRegion P L.kind w := hkind.symm ▸ hw
  have hConv : MeijerGConvergesLog P w :=
    ⟨_, L, hL, hw', integrable_meijerG_contour hL hw', rfl⟩
  have h₀ := (withCoordinates_splitBottom_eq P 0).trans (meijerSplitBottom_zero P)
  have hA := congrArg MeijerGParameters.a h₀
  have hB := congrArg MeijerGParameters.b h₀
  have hc := (continuous_splitBottomCoordinates P).continuousAt (x := (0 : ℂ))
  have hWithin : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hValid := (eventually_valid_withCoordinates P hP hc hA hB).filter_mono hWithin
  have hLimit := (tendsto_meijerGLog_withCoordinates P hP hConv hc hA hB).mono_left hWithin
  refine hLimit.congr' ?_
  filter_upwards [hValid, eventually_simpleBottom_split hP] with t ht hs
  rw [withCoordinates_splitBottom_eq] at ht ⊢
  exact (meijerG_regularized_residue_expansion ht hs (by
    simpa only [MeijerResidueRegion, meijerSplitBottom_q, show (meijerSplitBottom P t).p = P.p
      from rfl] using hw))

/-! ## Distinct bottom-pole expansion for equal parameter counts -/

open Metric in
section

/-- Gamma is meromorphic at each possible residue location. -/
private theorem meromorphicAt_Gamma_for_residues (z : ℂ) : MeromorphicAt Gamma z := by
  have H := (differentiable_one_div_Gamma.analyticAt z).meromorphicAt.inv
  change MeromorphicAt (fun t => ((Gamma t)⁻¹)⁻¹) z at H
  simpa only [inv_inv] using H

/-- The finite Gamma quotient and exponential give a meromorphic Meijer kernel. -/
private theorem meromorphicAt_meijerGKernelLog (P : MeijerGParameters) (w z : ℂ) :
    MeromorphicAt (meijerGKernelLog P w) z := by
  have hProd (L : List ℂ) (F : ℂ → ℂ → ℂ)
      (hF : ∀ a : ℂ, MeromorphicAt (F a) z) :
      MeromorphicAt (fun t => (L.map (fun x => F x t)).prod) z := by
    induction L with
    | nil => simpa only [List.map_nil, List.prod_nil] using
        (MeromorphicAt.const (1 : ℂ) z)
    | cons x L ih =>
      change MeromorphicAt ((F x) * fun t => (L.map (fun x => F x t)).prod) z
      exact (hF x).mul ih
  have h1 (a : ℂ) : MeromorphicAt (fun t => Gamma (a - t)) z :=
    (meromorphicAt_Gamma_for_residues (a - z)).comp_analyticAt (by fun_prop)
  have h2 (a : ℂ) : MeromorphicAt (fun t => Gamma (1 - a + t)) z :=
    (meromorphicAt_Gamma_for_residues (1 - a + z)).comp_analyticAt (by fun_prop)
  unfold meijerGKernelLog
  exact ((((hProd _ _ h1).mul (hProd _ _ h2)).mul
    (hProd _ _ fun a => (h2 a).inv)).mul (hProd _ _ fun a => (h1 a).inv)).mul
      ((show AnalyticAt ℂ (fun t : ℂ => exp (t * w)) z by fun_prop).meromorphicAt)

/-- All left pole families have real parts bounded above. -/
private theorem exists_leftPole_re_bound (P : MeijerGParameters) :
    ∃ B : ℝ, ∀ a ∈ P.a.take P.n, ∀ k : ℕ, (a - 1 - (k : ℂ)).re ≤ B := by
  classical
  refine ⟨∑ a ∈ (P.a.take P.n).toFinset, |a.re|, fun a ha k => ?_⟩
  have hA : |a.re| ≤ ∑ c ∈ (P.a.take P.n).toFinset, |c.re| :=
    Finset.single_le_sum (f := fun z : ℂ => |z.re|) (fun _ _ => abs_nonneg _)
      (by simpa using ha)
  simp only [sub_re, one_re, Complex.natCast_re]
  linarith [le_abs_self a.re, Nat.cast_nonneg (α := ℝ) k]

/-- Sufficiently distant right-pole disks contain no further singularities away from their
centers. -/
private theorem eventually_analyticAt_of_mem_rightPole_disc (P : MeijerGParameters)
    {r : ℝ} (hSep : ∀ x ∈ P.b.take P.m, ∀ y ∈ P.b.take P.m, ∀ k : ℤ,
      x ≠ y + k → r < ‖x - (y + k)‖) {x : ℂ} (hx : x ∈ P.b.take P.m) (w : ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (x + (n : ℂ)) r, z ≠ x + (n : ℂ) →
      AnalyticAt ℂ (meijerGKernelLog P w) z := by
  obtain ⟨B, hB⟩ := exists_leftPole_re_bound P
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (B - x.re + r))] with n hn z hz hne
  have hNorm : ‖z - (x + (n : ℂ))‖ ≤ r := by simpa [dist_eq_norm] using hz
  have hRight (b : ℂ) (hb : b ∈ P.b.take P.m) (k : ℕ) : z ≠ b + k := by
    intro he
    have H := hSep x hx b hb ((k : ℤ) - n) (by
      push_cast
      intro hx'
      exact hne (by linear_combination he - hx'))
    have hEq : z - (x + (n : ℂ)) = -(x - (b + (((k : ℤ) - (n : ℤ)) : ℂ))) := by
      push_cast
      linear_combination he
    rw [hEq, norm_neg] at hNorm
    exact H.not_ge (by simpa only [Int.cast_sub, Int.cast_natCast] using hNorm)
  have hLeft (a : ℂ) (ha : a ∈ P.a.take P.n) (k : ℕ) : z ≠ a - 1 - k := by
    intro he
    have hRe := (abs_le.mp (abs_re_le_norm (z - (x + (n : ℂ))))).1
    rw [sub_re, add_re, Complex.natCast_re] at hRe
    have hH := hB a ha k
    rw [← he] at hH
    linarith
  have hDom : z ∈ P.poleDomain := ⟨hRight, hLeft⟩
  exact (differentiableOn_meijerGKernelLog P w).analyticOnNhd P.isOpen_poleDomain z hDom

set_option maxHeartbeats 650000 in
/-- Residue norms along a right pole progression are summable in the residue region. -/
private theorem summable_norm_meijerGKernelLog_residue_rightPole (P : MeijerGParameters)
    (hP : P.Valid) (hpq : P.p = P.q) {w : ℂ} (hw : w.re < 0)
    {x : ℂ} (hx : x ∈ P.b.take P.m) :
    Summable (fun n : ℕ => ‖residue (meijerGKernelLog P w) (x + (n : ℂ))‖) := by
  obtain ⟨r, hr, hSep⟩ := Complex.exists_dist_min_intTranslate (P.b.take P.m)
  have hSine (b : ℂ) (hb : b ∈ P.b.take P.m) : ∃ A > 0, ∀ᶠ z in rightCircleTrain x r,
      A * Real.exp (π * |z.im|) ≤ ‖sin ((π : ℂ) * (b - z))‖ :=
    Complex.eventually_norm_sin_ge_of_rightCircleTrain hr (hSep x hx b hb)
  obtain ⟨C, hC, K, hKernel⟩ := eventually_meijerGKernelLog_right_bound_of_tendsto
    P hP w (Complex.tendsto_re_rightCircleTrain_atTop x r) hSine hpq.le
  let A : ℝ := 1 + |x.re| + r
  let B : ℝ := |x.im| + r
  let D : ℝ := C * A ^ K * (1 + B) ^ K *
    Real.exp (w.re * (x.re - r) + |P.verticalGap w| * B)
  have hA : 1 ≤ A := by dsimp only [A]; linarith [abs_nonneg x.re]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hBound : ∀ᶠ n : ℕ in atTop, ∀ u ∈ sphere (0 : ℂ) r,
      ‖meijerGKernelLog P w (x + (n : ℂ) + u)‖ ≤
        D * (1 + (n : ℝ)) ^ K * Real.exp (w.re * n) := by
    have hRe := (Complex.tendsto_re_rightCircleTrain_atTop x r).eventually (eventually_ge_atTop 0)
    have hK := (Complex.eventually_rightCircleTrain_iff x r _).mp (hKernel.and hRe)
    filter_upwards [hK] with n H u hu
    obtain ⟨hN, hPos⟩ := H u hu
    let z := x + (n : ℂ) + u
    have hnorm : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hRe₁ : x.re + (n : ℝ) - r ≤ z.re := by
      simp only [z, add_re, Complex.natCast_re]
      linarith [(abs_le.mp (abs_re_le_norm u)).1]
    have hRe₂ : 1 + z.re ≤ A * (1 + (n : ℝ)) := by
      simp only [z, add_re, Complex.natCast_re]
      dsimp only [A] at hA ⊢
      nlinarith [(abs_le.mp (abs_re_le_norm u)).2, le_abs_self x.re,
        mul_nonneg (sub_nonneg.mpr hA) (Nat.cast_nonneg (α := ℝ) n)]
    have hAbs : |z.im| ≤ B := by
      simp only [z, B, add_im, Complex.natCast_im, add_zero]
      exact (abs_add_le _ _).trans (add_le_add_right ((abs_im_le_norm u).trans hnorm.le) _)
    have hERe : Real.exp (w.re * z.re) ≤
        Real.exp (w.re * (x.re - r)) * Real.exp (w.re * n) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (neg_nonneg.mpr hw.le) (sub_nonneg.mpr hRe₁)]
    have hEIm : Real.exp (-(P.verticalGap w * |z.im|)) ≤
        Real.exp (|P.verticalGap w| * B) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -P.verticalGap w * |z.im| := by ring
        _ ≤ |P.verticalGap w| * |z.im| :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)
    simp only [hpq, Nat.sub_self, pow_zero, mul_one] at hN
    calc
      ‖meijerGKernelLog P w z‖ ≤
          C * (1 + z.re) ^ K * Real.exp (w.re * z.re) *
            ((1 + |z.im|) ^ K * Real.exp (-(P.verticalGap w * |z.im|))) := hN
      _ ≤ C * (A * (1 + (n : ℝ))) ^ K *
          (Real.exp (w.re * (x.re - r)) * Real.exp (w.re * n)) *
            ((1 + B) ^ K * Real.exp (|P.verticalGap w| * B)) := by gcongr
      _ = _ := by dsimp only [D]; rw [Real.exp_add, mul_pow]; ring
  have hRes : ∀ᶠ n : ℕ in atTop, ‖residue (meijerGKernelLog P w) (x + (n : ℂ))‖ ≤
      (r * D) * ((1 + (n : ℝ)) ^ K * Real.exp (w.re * n)) := by
    filter_upwards [hBound, eventually_analyticAt_of_mem_rightPole_disc P hSep hx w]
      with n hNb hn
    let z := x + (n : ℂ)
    have hCirc := circleIntegral_eq_residue (mem_ball_self hr : z ∈ ball z r)
      (meromorphicAt_meijerGKernelLog P w z) hn
    have hNb' (s : ℂ) (hs : s ∈ sphere z r) :
        ‖meijerGKernelLog P w s‖ ≤ D * (1 + (n : ℝ)) ^ K * Real.exp (w.re * n) := by
      have hw : s - z ∈ sphere (0 : ℂ) r := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
      simpa only [z, add_sub_cancel] using hNb (s - z) hw
    have hR := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hNb'
    rw [hCirc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul] at hR
    convert hR using 1 ; ring
  have hS : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ K * Real.exp (w.re * n)) := by
    have H := (Real.summable_pow_mul_exp_neg_nat_mul K (neg_pos.mpr hw)).comp_injective
      Nat.succ_injective
    have He : ∀ n : ℕ, (1 + (n : ℝ)) ^ K * Real.exp (w.re * n) =
        Real.exp (-w.re) * ((n + 1 : ℕ) : ℝ) ^ K *
          Real.exp (-(-w.re) * ((n + 1 : ℕ) : ℝ)) := by
      intro n
      simp only [neg_neg, Nat.cast_succ, mul_assoc]
      rw [add_comm 1 (n : ℝ), mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    exact (H.mul_left (Real.exp (-w.re))).congr (by
      intro n
      simpa only [Function.comp_apply, mul_assoc] using (He n).symm)
  have hBig : Asymptotics.IsBigO atTop
      (fun n : ℕ => ‖residue (meijerGKernelLog P w) (x + (n : ℂ))‖)
      (fun n : ℕ => (1 + (n : ℝ)) ^ K * Real.exp (w.re * n)) :=
    Asymptotics.IsBigO.of_bound (r * D) (by
      filter_upwards [hRes] with n hn
      have H : 0 ≤ (1 + (n : ℝ)) ^ K * Real.exp (w.re * n) := by positivity
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg H]
      exact hn)
  exact summable_of_isBigO_nat hS hBig

/-- Residues over distinct right poles are summable in the residue region. -/
private theorem summable_meijerGKernelLog_residue_rightPoleSet (P : MeijerGParameters)
    (hP : P.Valid) (hpq : P.p = P.q) {w : ℂ} (hw : w.re < 0) :
    Summable (fun z : rightPoleSet P => residue (meijerGKernelLog P w) z.1) := by
  let c (i : Fin P.m × ℕ) := ‖residue (meijerGKernelLog P w) (rightPoleRepresentative P hP i).1‖
  have hc : Summable c := (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr (by
    constructor
    · intro j
      have hj : P.b[j.val]! ∈ P.b.take P.m :=
        (MeijerGParameters.mem_take_bottom_iff hP).mpr ⟨j, rfl⟩
      change Summable (fun n : ℕ => ‖residue (meijerGKernelLog P w) (P.b[j.val]! + (n : ℂ))‖)
      exact summable_norm_meijerGKernelLog_residue_rightPole P hP hpq hw hj
    · exact (hasSum_fintype _).summable)
  obtain ⟨rep, hrep⟩ := (surjective_rightPoleRepresentative P hP).hasRightInverse
  have hs : Summable (fun z : rightPoleSet P => c (rep z)) := hc.comp_injective hrep.injective
  apply Summable.of_norm
  exact hs.congr fun z => by simp only [c, hrep z]

/-- An isolating circle computes the residue at a distinct right pole of arbitrary multiplicity.
-/
private theorem exists_rightPole_residue_circle (P : MeijerGParameters)
    (hP : P.Valid) (w : ℂ) (p : rightPoleSet P) :
    ∃ K : TauCeti.Contour.Cycle, K.IsIn P.poleDomain ∧
      (∀ z ∉ P.poleDomain, Cycle.windingNumber z K = if z = p.1 then 1 else 0) ∧
      Cycle.integral (meijerGKernelLog P w) K =
        (2 * (π : ℂ) * I) * residue (meijerGKernelLog P w) p.1 := by
  rcases p with ⟨p, x, hx, n, rfl⟩
  let p := x + (n : ℂ)
  let Q : MeijerGParameters := { P with m := 0 }
  have hQ : p ∈ Q.poleDomain := by
    refine ⟨by simp [Q], fun a ha k he => ?_⟩
    exact hP.2.2 a ha x hx (n + k) (by dsimp only [p] at he; push_cast; linear_combination -he)
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp Q.isOpen_poleDomain p hQ
  obtain ⟨δ, hδ, hSep⟩ := exists_dist_min_intTranslate (P.b.take P.m)
  let r := min (ε / 2) δ
  have hr : 0 < r := lt_min (half_pos hε) hδ
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrδ : r ≤ δ := min_le_right _ _
  have hD {z : ℂ} (hz : z ∈ closedBall p r) (hne : z ≠ p) : z ∈ P.poleDomain := by
    have hu := hBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrε))
    refine ⟨fun b hb k he => ?_, hu.2⟩
    have hX : x ≠ b + (((k : ℤ) - (n : ℤ)) : ℂ) := by
      push_cast
      intro hx'
      exact hne (by dsimp only [p]; linear_combination he - hx')
    have H := hSep x hx b hb ((k : ℤ) - n)
      (by simpa only [Int.cast_sub, Int.cast_natCast] using hX)
    have hNorm : ‖z - p‖ ≤ r := by simpa [dist_eq_norm] using hz
    have hEq : z - p = -(x - (b + (((k : ℤ) - (n : ℤ)) : ℂ))) := by
      dsimp only [p]
      push_cast
      linear_combination he
    rw [hEq, norm_neg] at hNorm
    exact H.not_ge (by simpa only [Int.cast_sub, Int.cast_natCast] using hNorm.trans hrδ)
  have hne {z : ℂ} (hz : z ∈ sphere p r) : z ≠ p := fun h =>
    hr.ne' (by simpa only [h, dist_self] using (Metric.mem_sphere.mp hz).symm)
  refine ⟨circleCycle p r, ?_, ?_, ?_⟩
  · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    exact fun z hz => hD (Metric.sphere_subset_closedBall hz) (hne hz)
  · intro z hz
    change Cycle.windingNumber z (circleCycle p r) = if z = p then 1 else 0
    by_cases h : z = p
    · rw [ite_eq_left h, h]
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by rwa [dist_self])
    · rw [ite_eq_right h]
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
        (lt_of_not_ge fun H => hz (hD (Metric.mem_closedBall.mpr H) h))
  · rw [Cycle.integral_circleCycle]
    exact circleIntegral_eq_residue (mem_ball_self hr) (meromorphicAt_meijerGKernelLog P w p)
      (fun z hz hne => (differentiableOn_meijerGKernelLog P w).analyticOnNhd
        P.isOpen_poleDomain z (hD hz hne))

/-- For equal parameter counts and a log argument in the left half-plane, the Meijer G value is
the sum of the signed residues at the distinct bottom poles. -/
theorem meijerG_hasSum_neg_residue_rightPoleSet (P : MeijerGParameters)
    (hP : P.Valid) (hpq : P.p = P.q) (hp : 1 ≤ P.p) {w : ℂ} (hw : w.re < 0) :
    HasSum (fun z : rightPoleSet P => -residue (meijerGKernelLog P w) z.1) (meijerGLog P w) := by
  let c := ∑' z : rightPoleSet P, -residue (meijerGKernelLog P w) z.1
  have hc : HasSum (fun z : rightPoleSet P => -residue (meijerGKernelLog P w) z.1) c :=
    (summable_meijerGKernelLog_residue_rightPoleSet P hP hpq hw).neg.hasSum
  obtain ⟨L, hkind, hL⟩ := meijerG_contour_exists P hP .rightLoop
  have hReg : MeijerGContourRegion P L.kind w := by rw [hkind]; exact Or.inr ⟨hpq, hp, hw⟩
  have hI := meijerG_integral_eq_of_distinct_right_residue_sum hL hkind hReg hc (fun z => by
    obtain ⟨K, hK, hW, hR⟩ := exists_rightPole_residue_circle P hP w z
    exact ⟨K, hK, hW, hR.trans (by ring)⟩)
  have he : meijerGLog P w = c := by
    have H : MeijerGHasValueLog P w ((2 * π * I)⁻¹ *
        ∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) :=
      ⟨L, hL, hReg, integrable_meijerG_contour hL hReg, rfl⟩
    rw [meijerGLog_eq_of_value H, hI, ← mul_assoc,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  rwa [he]

end

end DLMF.Hypergeometric
