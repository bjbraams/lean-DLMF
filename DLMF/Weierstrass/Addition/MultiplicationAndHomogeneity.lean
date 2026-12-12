/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.SpecialFunctions.Elliptic.LatticeContinuity
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Weierstrass.Basic.LatticesAndSigma
import DLMF.Weierstrass.Addition.SigmaDivisionProducts
import DLMF.Weierstrass.Relations.ThetaIdentities
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.Theta.Basic.Series
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Weierstrass multiplication and homogeneity

Division-point products and multiplication formulas follow DLMF §23.10.
The sigma normalization fixes the constants, while homogeneity controls
rescaling of the period lattice.

## Main results

* `HalfPeriods.divisionPoint`.
* `HalfPeriods.sigmaMultiplicationConstant`.
* `HalfPeriods.nomeProductG`.
-/

public noncomputable section

open Complex PeriodPair Filter Topology
open scoped Real

namespace DLMF.Weierstrass

namespace HalfPeriods

variable (H : HalfPeriods)

/-- The `n²` shifts `2jω₁/n + 2ℓω₃/n`, `0 ≤ j, ℓ < n`. -/
@[expose]
def divisionPoint (n j l : ℕ) : ℂ := 2 * j / n * H.ω₁ + 2 * l / n * H.ω₃

/-- Multiplying the division point by its index gives the corresponding lattice period. -/
private lemma natCast_mul_divisionPoint {n : ℕ} (hn : n ≠ 0) (j l : ℕ) :
    (n : ℂ) * H.divisionPoint n j l = 2 * j * H.ω₁ + 2 * l * H.ω₃ := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold divisionPoint; field_simp

/-- Membership after adding a division point implies the stated lattice membership. -/
private lemma mem_of_add_divisionPoint_mem {n : ℕ} (hn : n ≠ 0) {z : ℂ} (j l : ℕ)
    (h : z + H.divisionPoint n j l ∈ H.lattice) : (n : ℂ) * z ∈ H.lattice := by
  have h1 : (n : ℂ) * (z + H.divisionPoint n j l) ∈ H.lattice := by
    have := Submodule.smul_mem H.lattice (n : ℤ) h
    rw [mul_add]; simpa [zsmul_eq_mul, mul_add] using this
  have h2 : 2 * (j : ℂ) * H.ω₁ + 2 * l * H.ω₃ ∈ H.lattice :=
    H.mem_lattice_iff.mpr ⟨j, l, by push_cast; ring⟩
  have := sub_mem h1 h2
  rw [mul_add, natCast_mul_divisionPoint H hn] at this
  simpa using this

/-- Adding the stated division point preserves nonmembership in the lattice. -/
private lemma add_divisionPoint_not_mem {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : (n : ℂ) * z ∉ H.lattice) (j l : ℕ) : z + H.divisionPoint n j l ∉ H.lattice :=
  fun h => hz (mem_of_add_divisionPoint_mem H hn j l h)

/-- Division points differing by a lattice vector coincide. -/
private lemma divisionPoint_sub_mem {n : ℕ} (hn : n ≠ 0) {j l j' l' : ℕ} (hj : j < n)
    (hl : l < n) (hj' : j' < n) (hl' : l' < n)
    (h : H.divisionPoint n j l - H.divisionPoint n j' l' ∈ H.lattice) : j = j' ∧ l = l' := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : H.divisionPoint n j l - H.divisionPoint n j' l' =
      (((j - j' : ℤ) : ℚ) / (n : ℤ) : ℚ) * H.periodPair.ω₁ +
        (((l - l' : ℤ) : ℚ) / (n : ℤ) : ℚ) * H.periodPair.ω₂ := by
    simp only [divisionPoint, periodPair_ω₁, periodPair_ω₂]
    push_cast; field_simp; ring
  rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice,
    Rat.den_div_intCast_eq_one_iff _ _ (by exact_mod_cast hn),
    Rat.den_div_intCast_eq_one_iff _ _ (by exact_mod_cast hn)] at h
  have h1 := Int.eq_zero_of_abs_lt_dvd h.1 (by rw [abs_lt]; omega)
  have h2 := Int.eq_zero_of_abs_lt_dvd h.2 (by rw [abs_lt]; omega)
  omega

/-- For `nx ∈ 𝕃` exactly one shift `x + 2jω₁/n + 2ℓω₃/n` lies in `𝕃`. -/
private lemma exists_unique_add_divisionPoint_mem {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : (n : ℂ) * x ∈ H.lattice) :
    ∃ j₀ < n, ∃ l₀ < n, x + H.divisionPoint n j₀ l₀ ∈ H.lattice ∧
      ∀ j < n, ∀ l < n, x + H.divisionPoint n j l ∈ H.lattice → j = j₀ ∧ l = l₀ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hnpos : (0 : ℤ) < n := by omega
  obtain ⟨a, b, hab⟩ := H.mem_lattice_iff.mp hx
  set j₀ := ((-a) % (n : ℤ)).toNat with hj₀
  set l₀ := ((-b) % (n : ℤ)).toNat with hl₀
  have ej : (j₀ : ℤ) = -a - n * ((-a) / n) := by
    rw [hj₀, Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.emod_def]
  have el : (l₀ : ℤ) = -b - n * ((-b) / n) := by
    rw [hl₀, Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.emod_def]
  have hj₀n : j₀ < n := by
    have := Int.emod_lt_of_pos (-a) hnpos
    have h0 := Int.emod_nonneg (-a) hnz
    omega
  have hl₀n : l₀ < n := by
    have := Int.emod_lt_of_pos (-b) hnpos
    have h0 := Int.emod_nonneg (-b) hnz
    omega
  have hmem : x + H.divisionPoint n j₀ l₀ ∈ H.lattice := by
    refine H.mem_lattice_iff.mpr ⟨-((-a) / n), -((-b) / n), ?_⟩
    apply mul_left_cancel₀ hn'
    rw [mul_add, natCast_mul_divisionPoint H hn, hab]
    have ej' : ((j₀ : ℤ) : ℂ) = -a - n * (((-a) / n : ℤ) : ℂ) := by
      rw [ej]; push_cast; ring
    have el' : ((l₀ : ℤ) : ℂ) = -b - n * (((-b) / n : ℤ) : ℂ) := by
      rw [el]; push_cast; ring
    push_cast at ej' el' ⊢
    rw [ej', el']; ring
  refine ⟨j₀, hj₀n, l₀, hl₀n, hmem, fun j hj l hl h => ?_⟩
  refine divisionPoint_sub_mem H hn hj hl hj₀n hl₀n ?_
  simpa using sub_mem h hmem

/-- `∑_{j,ℓ} ζ(z + 2jω₁/n + 2ℓω₃/n) - nζ(nz)`, the difference in DLMF 23.10.12. -/
private def nTupleZetaDiff (n : ℕ) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, H.weierstrassZeta (z + H.divisionPoint n j l)) -
    n * H.weierstrassZeta (n * z)

/-- The normalized finite zeta difference is analytic at the stated point. -/
private lemma analyticAt_nTupleZetaDiff {n : ℕ} (hn : n ≠ 0) (x : ℂ) :
    AnalyticAt ℂ (H.nTupleZetaDiff n) x := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hζ := analyticOnNhd_weierstrassZeta H.periodPair
  by_cases hx : (n : ℂ) * x ∈ H.lattice
  · obtain ⟨j₀, hj₀, l₀, hl₀, hmem, huniq⟩ := exists_unique_add_divisionPoint_mem H hn hx
    set w := x + H.divisionPoint n j₀ l₀
    have heq : H.nTupleZetaDiff n = fun z =>
        (∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
          (H.weierstrassZeta (z + H.divisionPoint n j l) -
            if j = j₀ ∧ l = l₀ then 1 / (z + H.divisionPoint n j l - w) else 0)) -
        n * (H.weierstrassZeta (n * z) - 1 / (n * z - n * x)) := by
      funext z
      simp only [nTupleZetaDiff, Finset.sum_sub_distrib]
      have hs : (∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
          if j = j₀ ∧ l = l₀ then 1 / (z + H.divisionPoint n j l - w) else 0) =
          1 / (z - x) := by
        rw [Finset.sum_eq_single j₀, Finset.sum_eq_single l₀]
        · simp [w]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_range.mpr hl₀) h
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_range.mpr hj₀) h
      rw [hs]
      have : (n : ℂ) * (1 / (n * z - n * x)) = 1 / (z - x) := by
        rw [← mul_sub]
        by_cases hzx : z - x = 0
        · simp [hzx]
        · field_simp
      rw [mul_sub, this]; ring
    rw [heq]
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun j hj => Finset.analyticAt_fun_sum _
      fun l hl => ?_) (analyticAt_const.mul ?_)
    · by_cases hjl : j = j₀ ∧ l = l₀
      · obtain ⟨rfl, rfl⟩ := hjl
        simp only [and_self, ite_true]
        have := (analyticAt_weierstrassZeta_sub H.periodPair hmem).comp
          (f := fun z => z + H.divisionPoint n j l) (by fun_prop)
        exact this
      · simp only [hjl, ite_false, sub_zero]
        have hnm : x + H.divisionPoint n j l ∉ H.lattice := fun h =>
          hjl (huniq j (Finset.mem_range.mp hj) l (Finset.mem_range.mp hl) h)
        exact (hζ _ hnm).comp (f := fun z => z + H.divisionPoint n j l) (by fun_prop)
    · have h1 := (analyticAt_weierstrassZeta_sub H.periodPair hx).comp
        (f := fun z => (n : ℂ) * z) (by fun_prop)
      exact h1
  · refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _
      fun l _ => ?_) (analyticAt_const.mul ?_)
    · exact (hζ _ (add_divisionPoint_not_mem H hn hx j l)).comp
        (f := fun z => z + H.divisionPoint n j l) (by fun_prop)
    · exact (hζ _ hx).comp (f := fun z => (n : ℂ) * z) (by fun_prop)

/-- Separating the first term shifts a finite successor-range sum. -/
private lemma sum_range_succ_shift (g : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j + (g n - g 0) := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  linear_combination h2 - h1

/-- Translation by twice the first half-period adds its zeta quasi-period. -/
private lemma weierstrassZeta_add_two_mul_ω₁' {y : ℂ} (hy : y ∉ H.lattice) :
    H.weierstrassZeta (y + 2 * H.ω₁) = H.weierstrassZeta y + 2 * H.eta 1 :=
  H.weierstrassZeta_add_two_mul_halfPeriod hy (j := 1) (by simp)

/-- Translation by twice the third half-period adds its zeta quasi-period. -/
private lemma weierstrassZeta_add_two_mul_ω₃' {y : ℂ} (hy : y ∉ H.lattice) :
    H.weierstrassZeta (y + 2 * H.ω₃) = H.weierstrassZeta y + 2 * H.eta 3 :=
  H.weierstrassZeta_add_two_mul_halfPeriod hy (j := 3) (by simp)

/-- The lattice `𝕃/n` of the division points. -/
private abbrev divisionPeriodPair (n : ℕ) (hn : n ≠ 0) : PeriodPair :=
  scalePeriodPair (1 / (n : ℂ)) (by simp; exact_mod_cast hn) H.periodPair

/-- Membership in the divided period lattice has the stated integer-coordinate characterization. -/
private lemma mem_divisionPeriodPair_iff {n : ℕ} (hn : n ≠ 0) {z : ℂ} :
    z ∈ (H.divisionPeriodPair n hn).lattice ↔ (n : ℂ) * z ∈ H.lattice := by
  rw [mem_scalePeriodPair_lattice_iff, div_div_eq_mul_div, div_one, mul_comm]

/-- Translation by the first period preserves the finite zeta difference off the lattice. -/
private lemma nTupleZetaDiff_add_ω₁_of_not_mem {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : (n : ℂ) * z ∉ H.lattice) :
    H.nTupleZetaDiff n (z + 2 * H.ω₁ / n) = H.nTupleZetaDiff n z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set g : ℕ → ℂ := fun j => ∑ l ∈ Finset.range n, H.weierstrassZeta (z + H.divisionPoint n j l)
  have hg : ∀ j, ∑ l ∈ Finset.range n,
      H.weierstrassZeta (z + 2 * H.ω₁ / n + H.divisionPoint n j l) = g (j + 1) := by
    intro j; refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; simp only [divisionPoint]; push_cast; ring
  have hgn : g n = g 0 + n * (2 * H.eta 1) := by
    simp only [g]
    have hc : (n : ℂ) * (2 * H.eta 1) = ∑ _l ∈ Finset.range n, 2 * H.eta 1 := by simp
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← weierstrassZeta_add_two_mul_ω₁' H (add_divisionPoint_not_mem H hn hz 0 l)]
    congr 1; simp only [divisionPoint]; field_simp; ring
  have hnz : (n : ℂ) * (z + 2 * H.ω₁ / n) = n * z + 2 * H.ω₁ := by field_simp
  simp only [nTupleZetaDiff, hg, hnz, weierstrassZeta_add_two_mul_ω₁' H hz]
  rw [sum_range_succ_shift g n, hgn]
  simp only [g]; ring

/-- Translation by the third period preserves the finite zeta difference off the lattice. -/
private lemma nTupleZetaDiff_add_ω₃_of_not_mem {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : (n : ℂ) * z ∉ H.lattice) :
    H.nTupleZetaDiff n (z + 2 * H.ω₃ / n) = H.nTupleZetaDiff n z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hinner : ∀ j, ∑ l ∈ Finset.range n,
      H.weierstrassZeta (z + 2 * H.ω₃ / n + H.divisionPoint n j l) =
      ∑ l ∈ Finset.range n, H.weierstrassZeta (z + H.divisionPoint n j l) + 2 * H.eta 3 := by
    intro j
    set g : ℕ → ℂ := fun l => H.weierstrassZeta (z + H.divisionPoint n j l)
    have hg : ∀ l, H.weierstrassZeta (z + 2 * H.ω₃ / n + H.divisionPoint n j l) = g (l + 1) := by
      intro l; simp only [g]; congr 1; simp only [divisionPoint]; push_cast; ring
    have hgn : g n = g 0 + 2 * H.eta 3 := by
      simp only [g]
      rw [← weierstrassZeta_add_two_mul_ω₃' H (add_divisionPoint_not_mem H hn hz j 0)]
      congr 1; simp only [divisionPoint]; field_simp; ring
    simp only [hg]
    rw [sum_range_succ_shift g n, hgn]; ring
  have hnz : (n : ℂ) * (z + 2 * H.ω₃ / n) = n * z + 2 * H.ω₃ := by field_simp
  simp only [nTupleZetaDiff, hinner, hnz, weierstrassZeta_add_two_mul_ω₃' H hz,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The finite zeta difference is periodic in the period lattice. -/
private lemma nTupleZetaDiff_periodic {n : ℕ} (hn : n ≠ 0) {t : ℂ}
    (ht : t = 2 * H.ω₁ / n ∨ t = 2 * H.ω₃ / n) :
    Function.Periodic (H.nTupleZetaDiff n) t := by
  intro z
  have hc : Continuous fun z => H.nTupleZetaDiff n (z + t) - H.nTupleZetaDiff n z :=
    ((continuous_iff_continuousAt.mpr fun x => (analyticAt_nTupleZetaDiff H hn x).continuousAt)
      |>.comp (continuous_id.add continuous_const)).sub
      (continuous_iff_continuousAt.mpr fun x => (analyticAt_nTupleZetaDiff H hn x).continuousAt)
  have := PeriodPair.eq_zero_of_continuous_of_eq_zero_off_lattice (H.divisionPeriodPair n hn) hc
    (fun x hx => by
      rw [mem_divisionPeriodPair_iff] at hx
      rcases ht with rfl | rfl
      · rw [nTupleZetaDiff_add_ω₁_of_not_mem H hn hx, sub_self]
      · rw [nTupleZetaDiff_add_ω₃_of_not_mem H hn hx, sub_self]) z
  exact sub_eq_zero.mp this

/-- The entire periodic zeta difference is constant. -/
private lemma exists_nTupleZetaDiff_eq_const {n : ℕ} (hn : n ≠ 0) :
    ∃ c, ∀ z, H.nTupleZetaDiff n z = c := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set L' := H.divisionPeriodPair n hn
  have h1 : Function.Periodic (H.nTupleZetaDiff n) L'.ω₁ := by
    convert nTupleZetaDiff_periodic H hn (Or.inl rfl) using 1
    simp [L', scalePeriodPair]; ring
  have h2 : Function.Periodic (H.nTupleZetaDiff n) L'.ω₂ := by
    convert nTupleZetaDiff_periodic H hn (Or.inr rfl) using 1
    simp [L', scalePeriodPair]; ring
  obtain ⟨c, hc⟩ := exists_eq_const_of_periodic_of_order_nonneg L'
    (fun x => (analyticAt_nTupleZetaDiff H hn x).meromorphicAt)
    (fun z l hl => by
      obtain ⟨m, k, rfl⟩ := PeriodPair.mem_lattice.mp hl
      exact ((h1.int_mul m).add_period (h2.int_mul k)) z)
    (fun x => (analyticAt_nTupleZetaDiff H hn x).meromorphicOrderAt_nonneg)
  exact ⟨c, fun z => hc z (analyticAt_nTupleZetaDiff H hn z)⟩

/-- Translation by the sum of two periods adds the corresponding zeta quasi-periods. -/
private lemma weierstrassZeta_add_two_mul_ω₁_add_ω₃ {y : ℂ} (hy : y ∉ H.lattice) :
    H.weierstrassZeta (y + 2 * H.ω₁ + 2 * H.ω₃) =
      H.weierstrassZeta y + 2 * H.eta 1 + 2 * H.eta 3 := by
  have hy' : y + 2 * H.ω₁ ∉ H.lattice := fun h => hy (by
    simpa using sub_mem h H.two_mul_ω₁_mem)
  rw [weierstrassZeta_add_two_mul_ω₃' H hy', weierstrassZeta_add_two_mul_ω₁' H hy]

/-- The sum of the division-point zeta translates has its stated closed form. -/
private lemma sum_weierstrassZeta_sub_divisionPoint {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : (n : ℂ) * z ∉ H.lattice) :
    ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, H.weierstrassZeta (z - H.divisionPoint n j l) =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        H.weierstrassZeta (z + (2 * H.ω₁ / n + 2 * H.ω₃ / n) + H.divisionPoint n j l) -
      n ^ 2 * (2 * H.eta 1 + 2 * H.eta 3) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set t := 2 * H.ω₁ / n + 2 * H.ω₃ / n
  have hzt : (n : ℂ) * (z + t) ∉ H.lattice := by
    rw [show (n : ℂ) * (z + t) = n * z + 2 * H.ω₁ + 2 * H.ω₃ by simp only [t]; field_simp; ring]
    intro h; apply hz
    convert sub_mem (sub_mem h H.two_mul_ω₁_mem) H.two_mul_ω₃_mem using 1; ring
  have key : ∀ j ∈ Finset.range n, ∀ l ∈ Finset.range n,
      H.weierstrassZeta (z - H.divisionPoint n j l) =
      H.weierstrassZeta (z + t + H.divisionPoint n (n - 1 - j) (n - 1 - l)) -
        (2 * H.eta 1 + 2 * H.eta 3) := by
    intro j hj l hl
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    set y := z - H.divisionPoint n j l
    have e : z + t + H.divisionPoint n (n - 1 - j) (n - 1 - l) = y + 2 * H.ω₁ + 2 * H.ω₃ := by
      simp only [y, t, divisionPoint]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      field_simp; ring
    have hy : y ∉ H.lattice := fun h => add_divisionPoint_not_mem H hn hzt _ _ (by
      rw [e]; exact add_mem (add_mem h H.two_mul_ω₁_mem) H.two_mul_ω₃_mem)
    rw [e, weierstrassZeta_add_two_mul_ω₁_add_ω₃ H hy]; ring
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => key j hj l hl]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_range_reflect (fun j => ∑ l ∈ Finset.range n,
    H.weierstrassZeta (z + t + H.divisionPoint n j (n - 1 - l))) n]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_range_reflect (fun l => H.weierstrassZeta (z + t + H.divisionPoint n j l)) n]
  ring

/-- The finite zeta difference equals its normalization constant. -/
private lemma nTupleZetaDiff_eq {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    H.nTupleZetaDiff n z = n * (n - 1) * (H.eta 1 + H.eta 3) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨c, hc⟩ := exists_nTupleZetaDiff_eq_const H hn
  rw [hc z]
  set z₀ := H.ω₁ / n
  have hω : H.ω₁ ∉ H.lattice := by simpa using H.halfPeriod_notMem (j := 1) (by simp)
  have hz₀ : (n : ℂ) * z₀ ∉ H.lattice := by simp only [z₀]; field_simp; exact hω
  have hz₀' : (n : ℂ) * z₀ = H.ω₁ := by simp only [z₀]; field_simp
  have h3 := sum_weierstrassZeta_sub_divisionPoint H hn hz₀
  set t := 2 * H.ω₁ / n + 2 * H.ω₃ / n
  have h1 := hc (-z₀)
  have h2 := hc (z₀ + t)
  simp only [nTupleZetaDiff] at h1 h2
  have hneg : ∀ j l, H.weierstrassZeta (-z₀ + H.divisionPoint n j l) =
      -H.weierstrassZeta (z₀ - H.divisionPoint n j l) := by
    intro j l
    rw [show -z₀ + H.divisionPoint n j l = -(z₀ - H.divisionPoint n j l) by ring]
    exact weierstrassZeta_neg _ _
  have hneg' : H.weierstrassZeta ((n : ℂ) * -z₀) = -H.weierstrassZeta (n * z₀) := by
    rw [mul_neg]; exact weierstrassZeta_neg _ _
  have hnt : H.weierstrassZeta ((n : ℂ) * (z₀ + t)) =
      H.weierstrassZeta (n * z₀) + 2 * H.eta 1 + 2 * H.eta 3 := by
    rw [show (n : ℂ) * (z₀ + t) = n * z₀ + 2 * H.ω₁ + 2 * H.ω₃ by simp only [t]; field_simp; ring,
      weierstrassZeta_add_two_mul_ω₁_add_ω₃ H hz₀]
  simp only [hneg, hneg', Finset.sum_neg_distrib] at h1
  rw [hnt] at h2
  linear_combination (-1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h3

/-- DLMF 23.10.11 for `n ≥ 1`: `n²℘(nz) = ∑_{j,ℓ=0}^{n-1} ℘(z + 2jω₁/n + 2ℓω₃/n)` for
`nz ∉ 𝕃`. Stronger than DLMF, which assumes `n ≥ 2`. -/
@[dlmf 23.10.E11]
theorem weierstrassP_nsmul' {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : (n : ℂ) * z ∉ H.lattice) :
    (n : ℂ) ^ 2 * H.weierstrassP (n * z) =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, H.weierstrassP (z + H.divisionPoint n j l) := by
  have h0 : HasDerivAt (H.nTupleZetaDiff n) 0 z := by
    have : H.nTupleZetaDiff n = fun _ => (n * (n - 1) * (H.eta 1 + H.eta 3) : ℂ) :=
      funext (nTupleZetaDiff_eq H hn)
    rw [this]; exact hasDerivAt_const _ _
  have h1 : HasDerivAt (H.nTupleZetaDiff n)
      ((∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, -H.weierstrassP (z + H.divisionPoint n j l)) -
        n * (-H.weierstrassP (n * z) * n)) z := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_)
      (HasDerivAt.const_mul _ ?_)
    · exact (hasDerivAt_weierstrassZeta H.periodPair
        (add_divisionPoint_not_mem H hn hz j l)).comp_add_const z _
    · have := (hasDerivAt_weierstrassZeta H.periodPair hz).comp z
        ((hasDerivAt_id z).const_mul (n : ℂ))
      rw [mul_one] at this; exact this
  have := h1.unique h0
  simp only [Finset.sum_neg_distrib] at this
  linear_combination this

/-- DLMF 23.10.12 for every `n` and every `z`:
`nζ(nz) = -n(n-1)(η₁ + η₃) + ∑_{j,ℓ=0}^{n-1} ζ(z + 2jω₁/n + 2ℓω₃/n)`. With Lean's totalization
of `ζ` at lattice points (the regular part) the identity also holds for `nz ∈ 𝕃`. Stronger than
DLMF, which assumes `n ≥ 2` and `nz ∉ 𝕃`. -/
@[dlmf 23.10.E12]
theorem weierstrassZeta_nsmul' (n : ℕ) (z : ℂ) :
    (n : ℂ) * H.weierstrassZeta (n * z) = -(n * (n - 1)) * (H.eta 1 + H.eta 3) +
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        H.weierstrassZeta (z + H.divisionPoint n j l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have := nTupleZetaDiff_eq H hpos.ne' z
  simp only [nTupleZetaDiff] at this
  linear_combination -this

/-- DLMF 23.10.11: `n²℘(nz) = ∑_{j,ℓ=0}^{n-1} ℘(z + 2jω₁/n + 2ℓω₃/n)`, `n ≥ 2`, `nz ∉ 𝕃`. -/
@[dlmf 23.10.E11]
theorem weierstrassP_nsmul {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : (n : ℂ) * z ∉ H.lattice) :
    (n : ℂ) ^ 2 * H.weierstrassP (n * z) =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, H.weierstrassP (z + H.divisionPoint n j l) :=
  H.weierstrassP_nsmul' (by omega) hz

/-- DLMF 23.10.12: `nζ(nz) = -n(n-1)(η₁ + η₃) + ∑_{j,ℓ=0}^{n-1} ζ(z + 2jω₁/n + 2ℓω₃/n)`,
`n ≥ 2`, `nz ∉ 𝕃`. -/
@[dlmf 23.10.E12]
theorem weierstrassZeta_nsmul {n : ℕ} (_hn : 2 ≤ n) {z : ℂ} (_hz : (n : ℂ) * z ∉ H.lattice) :
    (n : ℂ) * H.weierstrassZeta (n * z) = -(n * (n - 1)) * (H.eta 1 + H.eta 3) +
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        H.weierstrassZeta (z + H.divisionPoint n j l) :=
  H.weierstrassZeta_nsmul' n z

/-- The constant `A_n` of 23.10.13, by the **corrected** DLMF 23.10.14:
`A_n = n ∏_{(j,ℓ) ≠ (0,0)} 1/σ((2jω₁ + 2ℓω₃)/n)`, `0 ≤ j, ℓ < n`.
Corrected from the printed DLMF formula: the printed index set `ℓ ≠ j` is wrong (relative error
0.71 at `n = 2`); the product runs over `(j, ℓ) ≠ (0, 0)`, excluding only the zero of `σ`. -/
@[expose,
  dlmf 23.10.E14]
def sigmaMultiplicationConstant (n : ℕ) : ℂ :=
  n * ∏ p ∈ (Finset.range n ×ˢ Finset.range n).erase (0, 0),
    1 / H.weierstrassSigma (H.divisionPoint n p.1 p.2)

/-- The division point with both indices zero is the origin. -/
private lemma divisionPoint_zero_zero (n : ℕ) : H.divisionPoint n 0 0 = 0 := by
  simp [divisionPoint]

/-- The product `∏_{j,ℓ} σ(z + 2jω₁/n + 2ℓω₃/n)` as a product over pairs. -/
private lemma prod_prod_eq_prod_product (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∏ j ∈ Finset.range n, ∏ l ∈ Finset.range n, f j l =
      ∏ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 p.2 :=
  (Finset.prod_product' _ _ _).symm

/-- DLMF 23.10.13 for every `n` (with `A_n` as in the corrected 23.10.14). Stronger than DLMF,
which assumes `n ≥ 2`. -/
@[dlmf 23.10.E13]
theorem weierstrassSigma_nsmul' (n : ℕ) (z : ℂ) :
    H.weierstrassSigma (n * z) =
      H.sigmaMultiplicationConstant n * cexp (-(n * (n - 1)) * (H.eta 1 + H.eta 3) * z) *
      ∏ j ∈ Finset.range n, ∏ l ∈ Finset.range n,
        H.weierstrassSigma (z + H.divisionPoint n j l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [sigmaMultiplicationConstant, weierstrassSigma_eq_zero_of_mem _ (zero_mem _)]
  have hn : n ≠ 0 := hpos.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set κ : ℂ := n * (n - 1) * (H.eta 1 + H.eta 3)
  set S := Finset.range n ×ˢ Finset.range n
  set σ := Weierstrass.weierstrassSigma H.periodPair
  have hσd := differentiable_weierstrassSigma H.periodPair
  set P : ℂ → ℂ := fun z => ∏ p ∈ S, σ (z + H.divisionPoint n p.1 p.2)
  set g1 : ℂ → ℂ := fun z => σ (n * z) * cexp (κ * z)
  set U : Set ℂ := ((H.divisionPeriodPair n hn).lattice : Set ℂ)ᶜ
  have hU : IsOpen U := (H.divisionPeriodPair n hn).isClosed_lattice.isOpen_compl
  have hmemU : ∀ z, z ∈ U ↔ (n : ℂ) * z ∉ H.lattice := fun z => by
    simp only [U, Set.mem_compl_iff, SetLike.mem_coe, mem_divisionPeriodPair_iff]
  have hne : ∀ y, y ∉ H.lattice → σ y ≠ 0 := fun y hy =>
    (weierstrassSigma_eq_zero_iff _).not.mpr hy
  have hP0 : ∀ z, z ∈ U → P z ≠ 0 := fun z hz => Finset.prod_ne_zero_iff.mpr fun p _ =>
    hne _ (add_divisionPoint_not_mem H hn ((hmemU z).mp hz) _ _)
  have hg10 : ∀ z, z ∈ U → g1 z ≠ 0 := fun z hz =>
    mul_ne_zero (hne _ ((hmemU z).mp hz)) (Complex.exp_ne_zero _)
  have hdP : ∀ z, z ∈ U → HasDerivAt P (P z * ∑ p ∈ S,
      H.weierstrassZeta (z + H.divisionPoint n p.1 p.2)) z := by
    intro z hz
    have := HasDerivAt.fun_finsetProd (u := S) (x := z)
      (f := fun p y => σ (y + H.divisionPoint n p.1 p.2))
      (f' := fun p => H.weierstrassZeta (z + H.divisionPoint n p.1 p.2) *
        σ (z + H.divisionPoint n p.1 p.2)) (fun p _ => by
        have h := (hσd (z + H.divisionPoint n p.1 p.2)).hasDerivAt.comp_add_const z
          (H.divisionPoint n p.1 p.2)
        rwa [deriv_weierstrassSigma_eq_mul _
          (add_divisionPoint_not_mem H hn ((hmemU z).mp hz) _ _)] at h)
    convert this using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [P]
    rw [smul_eq_mul, ← Finset.prod_erase_mul _ _ hp]
    ring
  have hdg1 : ∀ z, z ∈ U → HasDerivAt g1
      (g1 z * (n * H.weierstrassZeta (n * z) + κ)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z => σ (n * z)) (H.weierstrassZeta (n * z) * σ (n * z) * n) z := by
      have h := (hσd (n * z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul (n : ℂ))
      rw [deriv_weierstrassSigma_eq_mul _ ((hmemU z).mp hz), mul_one] at h
      exact h
    have h2 : HasDerivAt (fun z => cexp (κ * z)) (cexp (κ * z) * κ) z := by
      have := ((hasDerivAt_id z).const_mul κ).cexp
      simpa using this
    convert h1.mul h2 using 1
    simp only [g1]; ring
  set h : ℂ → ℂ := fun z => g1 z / P z
  have hD : ∀ z ∈ U, HasDerivAt h 0 z := by
    intro z hz
    have hF := nTupleZetaDiff_eq H hn z
    simp only [nTupleZetaDiff] at hF
    rw [← Finset.sum_product'] at hF
    convert (hdg1 z hz).div (hdP z hz) (hP0 z hz) using 1
    rw [eq_div_iff (pow_ne_zero 2 (hP0 z hz))]
    linear_combination (g1 z * P z) * hF
  have hω : H.ω₁ ∉ H.lattice := by simpa using H.halfPeriod_notMem (j := 1) (by simp)
  have hz₀ : H.ω₁ / n ∈ U := by
    rw [hmemU]; rwa [mul_div_cancel₀ _ hn']
  have hconst : ∀ z ∈ U, h z = h (H.ω₁ / n) := fun z hz =>
    hU.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice _)
      (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hD y hy).deriv) hz hz₀
  set K := h (H.ω₁ / n)
  have hall : ∀ z, σ (n * z) = K * cexp (-κ * z) * P z := by
    intro z
    by_cases hz : z ∈ U
    · have := hconst z hz
      simp only [h, g1] at this
      rw [div_eq_iff (hP0 z hz)] at this
      have he : cexp (κ * z) * cexp (-κ * z) = 1 := by rw [← Complex.exp_add]; simp
      linear_combination cexp (-κ * z) * this - σ (n * z) * he
    · rw [hmemU, not_not] at hz
      obtain ⟨j₀, hj₀, l₀, hl₀, hmem, -⟩ := exists_unique_add_divisionPoint_mem H hn hz
      have hP : P z = 0 := Finset.prod_eq_zero (i := (j₀, l₀))
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj₀, Finset.mem_range.mpr hl₀⟩)
        (weierstrassSigma_eq_zero_of_mem _ hmem)
      rw [hP, mul_zero]; exact weierstrassSigma_eq_zero_of_mem _ hz
  have h00 : ((0, 0) : ℕ × ℕ) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hpos, Finset.mem_range.mpr hpos⟩
  set Q : ℂ → ℂ := fun z => ∏ p ∈ S.erase (0, 0), σ (z + H.divisionPoint n p.1 p.2)
  have hPQ : ∀ z, P z = σ z * Q z := fun z => by
    simp only [P, Q]
    rw [← Finset.mul_prod_erase S _ h00, divisionPoint_zero_zero, add_zero]
  have hQd : Differentiable ℂ Q := by
    simp only [Q]
    exact Differentiable.fun_finsetProd fun p _ => hσd.comp (differentiable_id.add_const _)
  have hσ0 : σ 0 = 0 := weierstrassSigma_eq_zero_of_mem _ (zero_mem _)
  have hL : HasDerivAt (fun z => σ (n * z)) n 0 := by
    have h0 : HasDerivAt σ 1 ((n : ℂ) * 0) := by
      simpa using hasDerivAt_weierstrassSigma_zero H.periodPair
    have := h0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ))
    simp only [one_mul, mul_one] at this; exact this
  have hR : HasDerivAt (fun z => K * cexp (-κ * z) * P z) (K * Q 0) 0 := by
    have he : HasDerivAt (fun z => K * cexp (-κ * z)) (K * (cexp (-κ * 0) * -κ)) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul (-κ)).cexp.const_mul K
      simpa using this
    have hp : HasDerivAt P (1 * Q 0 + σ 0 * deriv Q 0) 0 := by
      rw [show P = fun z => σ z * Q z from funext hPQ]
      exact (hasDerivAt_weierstrassSigma_zero H.periodPair).mul (hQd 0).hasDerivAt
    convert he.mul hp using 1
    rw [hPQ 0, hσ0]; simp
  rw [show (fun z => σ (n * z)) = fun z => K * cexp (-κ * z) * P z from funext hall] at hL
  have hKQ : (n : ℂ) = K * Q 0 := hL.unique hR
  have hQ0 : Q 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => hne _ fun hmem => ?_
    obtain ⟨hp0, hpS⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    have := divisionPoint_sub_mem H hn (Finset.mem_range.mp hp1) (Finset.mem_range.mp hp2)
      hpos hpos (by simpa [divisionPoint_zero_zero] using hmem)
    exact hp0 (Prod.ext this.1 this.2)
  have hK : H.sigmaMultiplicationConstant n = K := by
    simp only [sigmaMultiplicationConstant, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hKQ]
    simp only [Q, zero_add] at hQ0 ⊢
    rw [mul_one_div]; exact mul_div_cancel_right₀ K hQ0
  have hexp : -(n * (n - 1) : ℂ) * (H.eta 1 + H.eta 3) * z = -κ * z := by simp only [κ]; ring
  rw [hK, hexp, prod_prod_eq_prod_product]
  exact hall z

/-- DLMF 23.10.13: `σ(nz) = A_n e^{-n(n-1)(η₁+η₃)z} ∏_{j,ℓ=0}^{n-1} σ(z + 2jω₁/n + 2ℓω₃/n)`,
`n ≥ 2`, `z ∈ ℂ`, with `A_n` as in the corrected 23.10.14. -/
@[dlmf 23.10.E13]
theorem weierstrassSigma_nsmul {n : ℕ} (_hn : 2 ≤ n) (z : ℂ) :
    H.weierstrassSigma (n * z) =
      H.sigmaMultiplicationConstant n * cexp (-(n * (n - 1)) * (H.eta 1 + H.eta 3) * z) *
      ∏ j ∈ Finset.range n, ∏ l ∈ Finset.range n,
        H.weierstrassSigma (z + H.divisionPoint n j l) :=
  H.weierstrassSigma_nsmul' n z

/-- `G = ∏_{n≥1} (1 - q^{2n})`, `q = e^{πiω₃/ω₁}` (DLMF 23.10.16). -/
@[expose,
  dlmf 23.10.E16]
def nomeProductG : ℂ := ∏' n : ℕ, (1 - H.nome ^ (2 * (n + 1)))

section

open Finset DLMF.Elliptic DLMF.QSeries DLMF.Theta SigmaDivisionProducts

/-- Nome product expressed through the infinite q-Pochhammer symbol. -/
private theorem nomeProductG_eq_qPochhammerInf (H : HalfPeriods) :
    H.nomeProductG = qPochhammerInf (H.nome ^ 2) (H.nome ^ 2) := by
  rw [nomeProductG, qPochhammerInf]
  apply tprod_congr
  intro k
  rw [pow_mul, pow_succ']

/-- Multiplicative theta product for Weierstrass sigma. -/
private theorem sigma_eq_multiplicative_theta_product (H : HalfPeriods) (z : ℂ) :
    let q := H.nome ^ 2
    let u := π * z / (2 * H.ω₁)
    let t := cexp (2 * I * u)
    H.weierstrassSigma z =
      (I * H.ω₁ / (π * H.nomeProductG ^ 2)) *
        cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) * cexp (-I * u) *
          ((1 - t) * qPochhammerInf (q * t) q * qPochhammerInf (q * t⁻¹) q) := by
  let e := cexp (π * I * H.tau / 4)
  let q := H.nome ^ 2
  let u := π * z / (2 * H.ω₁)
  let t := cexp (2 * I * u)
  change _ = _ * _ * cexp (-I * u) *
    ((1 - t) * qPochhammerInf (q * t) q * qPochhammerInf (q * t⁻¹) q)
  have hq : ‖q‖ < 1 := norm_nome_sq_lt_one H.tau_im_pos
  have hG : H.nomeProductG ≠ 0 := by
    rw [nomeProductG_eq_qPochhammerInf]
    exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hd : jacobiThetaOneDerivNullTau H.tau = 2 * e * H.nomeProductG ^ 3 := by
    rw [(jacobiThetaOneDerivNullTau_prod H.tau_im_pos).2.2,
      nomeProductG_eq_qPochhammerInf, H.nome_def]
  have he := thetaOneTau_eq_multiplicative_product u H.tau_im_pos
  change jacobiThetaOneTau u H.tau = _ at he
  rw [← H.nome_def, ← nomeProductG_eq_qPochhammerInf] at he
  change _ = I * e * cexp (-I * u) * (1 - t) *
    (H.nomeProductG * qPochhammerInf (q * t) q * qPochhammerInf (q * t⁻¹) q) at he
  rw [H.weierstrassSigma_eq_theta, hd, he]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he₀ : e ≠ 0 := exp_ne_zero _
  field_simp [hπ, hG, he₀]

/-- Theta argument of a division point. -/
private def divisionThetaArgument (H : HalfPeriods) (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  π * H.divisionPoint n p.1 p.2 / (2 * H.ω₁)

/-- Explicit formula for the division argument. -/
private theorem divisionThetaArgument_eq (H : HalfPeriods) (n : ℕ) (p : ℕ × ℕ) :
    divisionThetaArgument H n p = π / n * ((p.1 : ℂ) + (p.2 : ℂ) * H.tau) := by
  unfold divisionThetaArgument divisionPoint HalfPeriods.tau
  field_simp [H.ω₁_ne_zero]

/-- Exponential representation of a division multiplier. -/
private theorem divisionMultiplier_eq_exp (H : HalfPeriods) (n : ℕ) (p : ℕ × ℕ) :
    cexp (2 * I * divisionThetaArgument H n p) =
      divisionMultiplier (cexp (2 * π * I / n)) (cexp (2 * π * I * H.tau / n)) p := by
  rw [divisionThetaArgument_eq, divisionMultiplier, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  ring

/-- Power of a division multiplier in terms of the nome. -/
private theorem divisionMultiplier_nome_pow (H : HalfPeriods) {n : ℕ} (hn : 0 < n) :
    cexp (2 * π * I * H.tau / n) ^ n = H.nome ^ 2 := by
  rw [← Complex.exp_nat_mul, H.nome_def, pow_two, ← Complex.exp_add]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring

/-- Double the triangular number to recover the consecutive product. -/
private theorem mul_pred_div_two_mul_two (n : ℕ) :
    (n * (n - 1) / 2) * 2 = n * (n - 1) := by
  rw [← Finset.sum_range_id_mul_two n, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- Complex cast of the triangular number. -/
private theorem cast_mul_pred_div_two {n : ℕ} (hn : 0 < n) :
    ((n * (n - 1) / 2 : ℕ) : ℂ) = n * (n - 1) / 2 := by
  have h := congrArg (fun m : ℕ => (m : ℂ)) (mul_pred_div_two_mul_two n)
  push_cast [Nat.cast_sub (Nat.one_le_of_lt hn)] at h
  linear_combination h / 2

/-- Total theta argument over the division grid. -/
private theorem sum_divisionThetaArgument (H : HalfPeriods) {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ divisionIndices n, divisionThetaArgument H n p) =
      π * ((n * (n - 1) / 2 : ℕ) : ℂ) * (1 + H.tau) := by
  simp_rw [divisionThetaArgument_eq, ← Finset.mul_sum]
  have h := sum_divisionIndices_linear hn 1 H.tau
  simp only [mul_one] at h
  rw [h, cast_mul_pred_div_two hn]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Sum of squared division points. -/
private theorem sum_divisionPoint_sq (H : HalfPeriods) {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ divisionIndices n, H.divisionPoint n p.1 p.2 ^ 2) =
      2 * (n - 1 : ℂ) * ((2 * n - 1) * (H.ω₁ ^ 2 + H.ω₃ ^ 2) +
        3 * (n - 1) * H.ω₁ * H.ω₃) / 3 := by
  have he (p : ℕ × ℕ) : H.divisionPoint n p.1 p.2 =
      (p.1 : ℂ) * (2 * H.ω₁ / n) + (p.2 : ℂ) * (2 * H.ω₃ / n) := by
    unfold divisionPoint
    ring
  simp_rw [he, sum_divisionIndices_sq hn]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring

/-- Exponential phase from the division product. -/
private theorem divisionThetaPhase (H : HalfPeriods) {n : ℕ} (hn : 0 < n) :
    cexp (-I * ∑ p ∈ divisionIndices n, divisionThetaArgument H n p) =
      (I ^ (n * (n - 1) / 2 * 2))⁻¹ * (H.nome ^ (n * (n - 1) / 2))⁻¹ := by
  let T := n * (n - 1) / 2
  rw [sum_divisionThetaArgument H hn]
  change cexp (-I * (π * (T : ℂ) * (1 + H.tau))) = (I ^ (T * 2))⁻¹ * (H.nome ^ T)⁻¹
  have he : -I * (π * (T : ℂ) * (1 + H.tau)) =
      -((T : ℂ) * (π * I)) + -((T : ℂ) * (π * I * H.tau)) := by ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_nat_mul,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← H.nome_def, ← Complex.I_sq, ← pow_mul,
    Nat.mul_comm 2 T]

/-- Imaginary multiple of the division phase. -/
private theorem divisionThetaPhase_I (n : ℕ) (hn : 0 < n) :
    I ^ (n ^ 2 - 1) * (I ^ (n * (n - 1) / 2 * 2))⁻¹ = I ^ (n - 1) := by
  have hn₂ : n ≤ n ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right' (Nat.one_le_of_lt hn)
  have heq : n ^ 2 - 1 - n * (n - 1) = n - 1 := by
    rw [Nat.mul_sub, ← pow_two, Nat.mul_one]
    omega
  have hle : n * (n - 1) ≤ n ^ 2 - 1 := by
    rw [Nat.mul_sub, ← pow_two, Nat.mul_one]
    omega
  rw [mul_pred_div_two_mul_two, ← pow_sub₀ I I_ne_zero hle, heq]

/-- DLMF 23.10.15, **corrected** (`π` in place of the printed `π²`):
`A_n = (πG²/ω₁)^{n²-1} q^{n(n-1)/2} i^{-(n-1)}
exp(-((n-1)η₁/(3ω₁))((2n-1)(ω₁² + ω₃²) + 3(n-1)ω₁ω₃))`, `n ≥ 2`.
Corrected from the printed DLMF formula: the printed `π²` should be `π`; with `π` the ratio of
the two sides is exactly 1, with `π²` it is `π^{-(n²-1)}` (n = 2, 3, 4, three lattices). -/
@[dlmf 23.10.E15]
theorem sigmaMultiplicationConstant_eq {n : ℕ} (hn : 2 ≤ n) :
    H.sigmaMultiplicationConstant n = (π * H.nomeProductG ^ 2 / H.ω₁) ^ (n ^ 2 - 1) *
      H.nome ^ (n * (n - 1) / 2) / I ^ (n - 1) *
      cexp (-((n - 1 : ℂ) * H.eta 1 / (3 * H.ω₁)) *
        ((2 * n - 1) * (H.ω₁ ^ 2 + H.ω₃ ^ 2) + 3 * (n - 1) * H.ω₁ * H.ω₃)) := by
  let N := n ^ 2 - 1
  let T := n * (n - 1) / 2
  let D := π * H.nomeProductG ^ 2 / H.ω₁
  let E := -((n - 1 : ℂ) * H.eta 1 / (3 * H.ω₁)) *
    ((2 * n - 1) * (H.ω₁ ^ 2 + H.ω₃ ^ 2) + 3 * (n - 1) * H.ω₁ * H.ω₃)
  have hn' : 0 < n := by omega
  let q := H.nome ^ 2
  let ζ := cexp (2 * π * I / n)
  let ρ := cexp (2 * π * I * H.tau / n)
  let f (p : ℕ × ℕ) := (1 - divisionMultiplier ζ ρ p) *
    qPochhammerInf (q * divisionMultiplier ζ ρ p) q *
    qPochhammerInf (q * (divisionMultiplier ζ ρ p)⁻¹) q
  have hq : ‖q‖ < 1 := norm_nome_sq_lt_one H.tau_im_pos
  have hq₀ : q ≠ 0 := by
    dsimp only [q]
    rw [H.nome_def]
    exact pow_ne_zero _ (exp_ne_zero _)
  have hF : ∏ p ∈ divisionIndices n, f p = (n : ℂ) :=
    prod_theta_division_factors hn' hq hq₀ (Complex.isPrimitiveRoot_exp n hn'.ne')
      (divisionMultiplier_nome_pow H hn')
  have hS (p : ℕ × ℕ) : H.weierstrassSigma (H.divisionPoint n p.1 p.2) =
      (I * D⁻¹) * cexp (H.eta 1 / (2 * H.ω₁) * H.divisionPoint n p.1 p.2 ^ 2) *
        cexp (-I * divisionThetaArgument H n p) * f p := by
    have h := sigma_eq_multiplicative_theta_product H (H.divisionPoint n p.1 p.2)
    change _ = _ * _ * cexp (-I * divisionThetaArgument H n p) *
      ((1 - cexp (2 * I * divisionThetaArgument H n p)) *
        qPochhammerInf (q * cexp (2 * I * divisionThetaArgument H n p)) q *
        qPochhammerInf (q * (cexp (2 * I * divisionThetaArgument H n p))⁻¹) q) at h
    rw [divisionMultiplier_eq_exp] at h
    rw [h, show I * H.ω₁ / (π * H.nomeProductG ^ 2) = I * D⁻¹ by
      dsimp only [D]
      rw [inv_div, mul_div_assoc], mul_div_right_comm]
  have hE : H.eta 1 / (2 * H.ω₁) * (∑ p ∈ divisionIndices n, H.divisionPoint n p.1 p.2 ^ 2) =
      -E := by
    rw [sum_divisionPoint_sq H hn']
    simp only [E, div_eq_mul_inv, mul_inv_rev]
    ring
  have hprod :
      ∏ p ∈ divisionIndices n, H.weierstrassSigma (H.divisionPoint n p.1 p.2) =
        (n : ℂ) * (D ^ N * H.nome ^ T / I ^ (n - 1) * cexp E)⁻¹ := by
    simp_rw [hS]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, card_divisionIndices hn', ← Complex.exp_sum, ← Complex.exp_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hE, divisionThetaPhase H hn', hF]
    change (I * D⁻¹) ^ N * cexp (-E) * ((I ^ (T * 2))⁻¹ * (H.nome ^ T)⁻¹) * (n : ℂ) = _
    rw [mul_pow, inv_pow, Complex.exp_neg,
      show I ^ N * (D ^ N)⁻¹ * (cexp E)⁻¹ * ((I ^ (T * 2))⁻¹ * (H.nome ^ T)⁻¹) =
        (I ^ N * (I ^ (T * 2))⁻¹) * (D ^ N)⁻¹ * (H.nome ^ T)⁻¹ * (cexp E)⁻¹ by ac_rfl,
      divisionThetaPhase_I n hn']
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  change _ = D ^ N * H.nome ^ T / I ^ (n - 1) * cexp E
  simp only [sigmaMultiplicationConstant, one_div, Finset.prod_inv_distrib]
  change (n : ℂ) * (∏ p ∈ divisionIndices n, H.weierstrassSigma (H.divisionPoint n p.1 p.2))⁻¹ = _
  rw [hprod, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn'.ne'),
    mul_one]

end

end HalfPeriods

/-! ### Homogeneity (§23.10(iv)) -/

/-- DLMF 23.10.17: `℘(cz|c𝕃) = c⁻²℘(z|𝕃)`. -/
@[dlmf 23.10.E17]
theorem weierstrassP_scale (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) (z : ℂ) :
    ℘[scalePeriodPair c hc L] (c * z) = c⁻¹ ^ 2 * ℘[L] z := by
  simp only [PeriodPair.weierstrassP]
  rw [← (scalePeriodPairLatticeEquiv c hc L).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [scalePeriodPairLatticeEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, mul_pow]
  simp only [one_div, mul_inv, inv_pow]
  ring

/-- DLMF 23.10.18: `ζ(cz|c𝕃) = c⁻¹ζ(z|𝕃)`. -/
@[dlmf 23.10.E18]
theorem weierstrassZeta_scale (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassZeta (scalePeriodPair c hc L) (c * z) = c⁻¹ * L.weierstrassZeta z := by
  simp only [weierstrassZeta_def]
  rw [← (scalePeriodPairLatticeEquiv c hc L).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [scalePeriodPairLatticeEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow]
  simp only [mul_inv, div_eq_mul_inv]
  field_simp

/-- DLMF 23.10.19: `σ(cz|c𝕃) = cσ(z|𝕃)`. -/
@[dlmf 23.10.E19]
theorem weierstrassSigma_scale (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) (z : ℂ) :
    weierstrassSigma (scalePeriodPair c hc L) (c * z) = c * weierstrassSigma L z := by
  simp only [weierstrassSigma]
  rw [← (scalePeriodPairLatticeEquiv c hc L).tprod_eq, mul_assoc]
  congr 2
  refine tprod_congr fun l => ?_
  simp only [scalePeriodPairLatticeEquiv, Equiv.coe_fn_mk]
  rw [mul_div_mul_left _ _ hc, mul_pow, mul_pow,
    show c ^ 2 * z ^ 2 / (2 * (c ^ 2 * (l : ℂ) ^ 2)) = z ^ 2 / (2 * (l : ℂ) ^ 2) by
      rw [mul_left_comm 2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]]

end DLMF.Weierstrass
