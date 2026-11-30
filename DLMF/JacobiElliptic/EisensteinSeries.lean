/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.JacobiODE
public import DLMF.JacobiElliptic.PeriodsPolesZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.JacobiElliptic.SpecialValues.DerivativesAndResidues
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.JacobiElliptic.Basic.Properties
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import DLMF.JacobiElliptic.QuarterPeriodShifts
import DLMF.JacobiElliptic.SpecialValues.SpecialDerivatives
public import DLMF.JacobiElliptic.EisensteinSinTerms

/-!
# Eisenstein-type series for `ns` and `ds`

The identification of the Eisenstein-type series `G_ε(t) = ∑ₙ εⁿ π/sin(π(t - nτ))` (`ε = ±1`,
`Im τ > 0`) with `2K ns(2Kt)` and `2K ds(2Kt)`, and the Fourier expansion of such series; these
are the tools for the series of DLMF §22.11 and §22.12. The series itself, its lattice and its
Liouville characterization live in `DLMF.JacobiElliptic.EisensteinSinTerms`.

## Main results

* `tendsto_sum_Icc_neg_one_zpow_div_sub`: `∑_{|m| ≤ M} (-1)^m/(w - m) → π/sin(πw)` (from
  Mathlib's cotangent Mittag-Leffler expansion and `cot(x/2) - cot x = 1/sin x`).
* `jacobiPQ_s_eq_eisensteinSinSeries`: `2K ns(2Kt) = G₊(t)` and `2K ds(2Kt) = G₋(t)`.
* `hasSum_pi_div_sin_jacobiNs`, `hasSum_neg_one_zpow_pi_div_sin_jacobiDs`: the outer series
  of DLMF 22.12.11 and 22.12.12.
* `hasSum_fourier_of_hasSum_pi_div_sin`: expanding each `π/sin` term geometrically and
  interchanging the double series gives the Fourier coefficients (used for DLMF §22.11).
-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- `cot (x/2) - cot x = 1/sin x`. -/
private lemma cot_half_sub_cot {x : ℂ} (hx : sin x ≠ 0) : cot (x / 2) - cot x = 1 / sin x := by
  have h2 : x = 2 * (x / 2) := by ring
  have hs : sin (x / 2) ≠ 0 := by
    intro h; apply hx; rw [h2, sin_two_mul, h]; ring
  have hc : cos (x / 2) ≠ 0 := by
    intro h; apply hx; rw [h2, sin_two_mul, h]; ring
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin]
  conv_lhs => rw [h2, sin_two_mul, cos_two_mul]
  conv_rhs => rw [h2, sin_two_mul]
  rw [show x / 2 = x / 2 from rfl]
  field_simp
  ring

/-- The symmetric partial sums of `∑ (-1)^m/(w - m)`. -/
private lemma sum_Icc_neg_one_zpow_div_sub (w : ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ m / (w - m) =
      1 / w + ∑ n ∈ Finset.range M, (-1 : ℂ) ^ (n + 1) * cotTerm w n := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hI : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hI, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    have e1 : (-1 : ℂ) ^ (-((M : ℤ) + 1)) = (-1) ^ (M + 1) := by
      rw [zpow_neg, show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [show ((-1 : ℂ) ^ (M + 1))⁻¹ = (-1) ^ (M + 1) by
        rcases neg_one_pow_eq_or ℂ (M + 1) with h | h <;> rw [h] <;> norm_num]
    have e2 : (-1 : ℂ) ^ ((M : ℤ) + 1) = (-1) ^ (M + 1) := by
      rw [show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [e1, e2, cotTerm]
    push_cast
    ring

/-- The alternating Mittag-Leffler expansion `π/sin(πw) = lim ∑_{|m| ≤ M} (-1)^m/(w - m)`. -/
theorem tendsto_sum_Icc_neg_one_zpow_div_sub {w : ℂ} (hw : ∀ m : ℤ, w - m ≠ 0) :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ m / (w - m)) atTop
      (𝓝 (π / sin (π * w))) := by
  have hx := mem_integerComplement_of_sub_intCast_ne_zero hw
  have hx2 : w / 2 ∈ integerComplement := by
    rintro ⟨m, hm⟩; apply hw (2 * m); push_cast; rw [hm]; ring
  have hw0 : w ≠ 0 := by simpa using hw 0
  set f : ℕ → ℂ := fun n => if n % 2 = 1 then cotTerm w n else 0
  have hodd : HasSum f ((π * cot (π * (w / 2)) - 1 / (w / 2)) / 2) := by
    have he : HasSum (fun j => f (2 * j)) 0 := by
      convert hasSum_zero with j; simp [f]
    have ho : HasSum (fun j => f (2 * j + 1)) ((π * cot (π * (w / 2)) - 1 / (w / 2)) / 2) := by
      convert (hasSum_cotTerm' hx2).div_const 2 using 1
      funext j
      simp only [f, cotTerm, Nat.mul_add_mod_self_left, ite_true, show (1 : ℕ) % 2 = 1 from rfl]
      push_cast
      rw [show w - (2 * (j : ℂ) + 1 + 1) = 2 * (w / 2 - (j + 1)) by ring,
        show w + (2 * (j : ℂ) + 1 + 1) = 2 * (w / 2 + (j + 1)) by ring]
      simp only [one_div, mul_inv]
      ring
    simpa using he.even_add_odd ho
  have hc : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * cotTerm w n)
      (-(π * cot (π * w) - 1 / w) + 2 * ((π * cot (π * (w / 2)) - 1 / (w / 2)) / 2)) := by
    convert (hasSum_cotTerm' hx).neg.add (hodd.mul_left 2) using 1
    funext n
    simp only [f]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_right (by omega), pow_succ, (Nat.even_iff.mpr h).neg_one_pow]; ring
    · rw [ite_eq_left h, pow_succ, (Nat.odd_iff.mpr h).neg_one_pow]; ring
  have hlim := (hc.tendsto_sum_nat).const_add (1 / w)
  simp_rw [← sum_Icc_neg_one_zpow_div_sub] at hlim
  convert hlim using 2
  have hs : sin (π * w) ≠ 0 := sin_pi_mul_ne_zero hx
  have := cot_half_sub_cot hs
  rw [show π * (w / 2) = π * w / 2 by ring]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_mul_one_div (π : ℂ), ← this]
  field_simp
  ring

/-- `2Kτ = 2iK'`. -/
lemma two_mul_completeEllipticK_mul_jacobiTau {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    2 * completeEllipticK k * jacobiTau k = 2 * (I * completeEllipticKPrime k) := by
  have := completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk
  rw [jacobiTau]; field_simp

/-- A function with the pole dichotomy is analytic where its order is not negative. -/
theorem HasPoleDichotomy.analyticAt_of_not_neg {f : ℂ → ℂ} (hf : HasPoleDichotomy f) {z : ℂ}
    (h : ¬ meromorphicOrderAt f z < 0) : AnalyticAt ℂ f z :=
  (hf z).resolve_right fun h' => h h'.1

/-- `p s` (with `p ≠ s`) is analytic off the points congruent to `0`. -/
lemma analyticAt_jacobiPQ_s {k : ℂ} (hk : k ∈ jacobiModulusDomain) {p : JacobiLetter}
    (hp : p ≠ .s) {z : ℂ} (hz : z ∉ jacobiCongruentk 0 k) :
    AnalyticAt ℂ (fun w => jacobiPQ p .s w k) z := by
  have h := jacobiPQ_zeros_poles hk hp z
  by_cases hzp : z ∈ jacobiCongruentk (jacobiLetterPointk p k) k
  · refine (poleDichotomy_jacobiPQ hk hp).analyticAt_of_not_neg ?_
    rw [h.1.mpr hzp]; decide
  · exact (h.2.2 hzp hz).1

/-- A letter function is analytic at a point where its denominator letter is nonzero. -/
lemma analyticAt_jacobiPQ {k : ℂ} (hk : k ∈ jacobiModulusDomain) {p q : JacobiLetter}
    (hpq : p ≠ q) {z : ℂ} (hz : jacobiLetterTheta q (jacobiThetaArgument z k) (jacobiTau k) ≠ 0) :
    AnalyticAt ℂ (fun w => jacobiPQ p q w k) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((eventually_jacobiLetterTheta_ne_zero hk hz).mono fun _ hw =>
        (hasDerivAt_jacobiPQ hk hpq hw).differentiableAt)

/-- The Eisenstein-type series identity for `ns` (`ε = 1`) and `ds` (`ε = -1`):
`2K · ps(2Kt) = ∑ₙ εⁿ π/sin(π(t - nτ))` off the lattice. -/
lemma jacobiPQ_s_eq_eisensteinSinSeries {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    {p : JacobiLetter} {ε : ℂ}
    (hp : p = .n ∧ ε = 1 ∨ p = .d ∧ ε = -1) {t : ℂ} (ht : t ∉ eisensteinSinLattice (jacobiTau k)) :
    2 * completeEllipticK k * jacobiPQ p .s (2 * completeEllipticK k * t) k =
        eisensteinSinSeries ε (jacobiTau k) t := by
  have hτ := jacobiTau_im_pos hk
  have hK := completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk
  have hK2 : 2 * completeEllipticK k ≠ 0 := mul_ne_zero two_ne_zero hK
  have hε : ε = 1 ∨ ε = -1 := by rcases hp with h | h; exacts [Or.inl h.2, Or.inr h.2]
  have hps : p ≠ .s := by rcases hp with h | h <;> rw [h.1] <;> decide
  set K := completeEllipticK k
  set f : ℂ → ℂ := fun t => 2 * K * jacobiPQ p .s (2 * K * t) k with hfdef
  -- lattice correspondence
  have hlat : ∀ t, t ∉ eisensteinSinLattice (jacobiTau k) → 2 * K * t ∉ jacobiCongruentk 0 k := by
    rintro t ht ⟨m, n, hmn⟩
    apply ht
    refine ⟨m, n, ?_⟩
    have h2 := two_mul_completeEllipticK_mul_jacobiTau hk
    apply mul_left_cancel₀ hK2
    rw [hmn]; linear_combination (-(n : ℂ)) * h2
  have hdich : HasPoleDichotomy f := by
    have := (poleDichotomy_jacobiPQ hk (p := p) (q := .s) hps).comp (a := (2 * K)⁻¹)
        (inv_ne_zero hK2) hK2
    convert this using 2 with w
    rw [div_inv_eq_mul, mul_comm w]
  have hf1 : ∀ t, f (t + 1) = -f t := by
    intro t
    simp only [hfdef, show 2 * K * (t + 1) = 2 * K * t + 2 * K by ring]
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hs : jacobiPQ .n .s (2 * K * t + 2 * K) k = -jacobiPQ .n .s (2 * K * t) k :=
        (jacobiNs_shift hk _).2.2.2.1
      rw [hs]; ring
    · have hs : jacobiPQ .d .s (2 * K * t + 2 * K) k = -jacobiPQ .d .s (2 * K * t) k :=
        (jacobiDs_shift hk _).2.2.2.1
      rw [hs]; ring
  have hfτ : ∀ t, f (t + jacobiTau k) = ε * f t := by
    intro t
    have h2 : 2 * K * jacobiTau k = 2 * (I * completeEllipticKPrime k) :=
        two_mul_completeEllipticK_mul_jacobiTau hk
    simp only [hfdef, show 2 * K * (t + jacobiTau k) = 2 * K * t + 2 * K * jacobiTau k by ring,
      h2]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs : jacobiPQ .n .s (2 * K * t + 2 * (I * completeEllipticKPrime k)) k =
          jacobiPQ .n .s (2 * K * t) k := (jacobiNs_shift hk _).2.2.2.2.2
      rw [hs]; ring
    · have hs : jacobiPQ .d .s (2 * K * t + 2 * (I * completeEllipticKPrime k)) k =
          -jacobiPQ .d .s (2 * K * t) k := (jacobiDs_shift hk _).2.2.2.2.2
      rw [hs]; ring
  have hfodd : ∀ t, f (-t) = -f t := by
    intro t
    simp only [hfdef, show 2 * K * -t = -(2 * K * t) by ring, jacobiPQ_neg]
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hfan : ∀ t ∉ eisensteinSinLattice (jacobiTau k), AnalyticAt ℂ f t := by
    intro t ht
    have h := analyticAt_jacobiPQ_s hk hps (hlat t ht)
    have hl : AnalyticAt ℂ (fun t : ℂ => 2 * K * t) t := by fun_prop
    exact analyticAt_const.mul (h.comp hl)
  have hf0 : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun t => f t - π / sin (π * t)) =ᶠ[𝓝[≠] 0] A := by
    have hreg := jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (q := .n) (by decide)
    have hlin : AnalyticAt ℂ (fun t : ℂ => 2 * K * t) 0 := by fun_prop
    set N₁ : ℂ → ℂ := fun t => jacobiPQ p .n (2 * K * t) k
    set S₁ : ℂ → ℂ := fun t => jacobiSn (2 * K * t) k
    have hN₁ : AnalyticAt ℂ N₁ 0 := by
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp only [N₁, jacobiPQ_self]; exact analyticAt_const
      · exact (analyticAt_jacobiPQ hk (by decide) (by simpa using hreg)).comp_of_eq hlin
          (by simp)
    have hS₁ : AnalyticAt ℂ S₁ 0 :=
      (analyticAt_jacobiPQ hk (p := .s) (q := .n) (by decide)
          (by simpa using hreg)).comp_of_eq hlin
        (by simp)
    have hn₁ : N₁ 0 = 1 := by
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp [N₁, jacobiPQ_self]
      · simp only [N₁, mul_zero]; exact jacobiDn_zero hk
    have h0₁ : S₁ 0 = 0 := by simp only [S₁, mul_zero]; exact jacobiSn_zero hk
    have hd₁ : HasDerivAt S₁ (2 * K) 0 := by
      have h := (hasDerivAt_jacobiSn hk (z := 2 * K * 0) (by simpa using hreg)).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_mul (2 * K))
      simp only [mul_zero, jacobiCn_zero hk, jacobiDn_zero hk, mul_one, one_mul] at h
      exact h
    have hd₂ : HasDerivAt (fun t : ℂ => sin (π * t)) (π : ℂ) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).csin
      simpa using this
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    obtain ⟨A, hA, hev⟩ :=
        exists_analyticAt_eq_div_sub_div_of_residue_eq (a := 2 * K) (b := π) (N₂ := fun _ => 1)
      (S₂ := fun t => sin (π * t)) hN₁ analyticAt_const hS₁ (by fun_prop) h0₁ (by simp) hn₁ rfl
      hd₁ hd₂ hK2 hπ (by ring)
    refine ⟨A, hA, ?_⟩
    have hfe : ∀ᶠ t in 𝓝 (0 : ℂ), f t = 2 * K * N₁ t / S₁ t := by
      have h1 := (eventually_jacobiLetterTheta_ne_zero hk hreg)
      have ht : Tendsto (fun t : ℂ => 2 * K * t) (𝓝 0) (𝓝 0) := by
        have := (hlin.continuousAt.tendsto); simpa using this
      filter_upwards [ht.eventually h1] with t htn
      simp only [hfdef, N₁, S₁, jacobiSn]
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [jacobiPQ_eq_one_div, jacobiPQ_self]; ring
      · rw [jacobiPQ_eq_div (r := .n) (by decide) (by decide) (by decide) htn]; ring
    filter_upwards [hev, nhdsWithin_le_nhds hfe] with t h1 h2
    rw [← h1, h2]; ring
  have := eq_eisensteinSinSeries_of_quasiPeriodic hε hτ hdich hf1 hfτ hfodd hfan hf0 t ht
  exact this

/-- `ps(z) - 1/z` has a removable singularity at `0` for `p ≠ s` (the simple pole of `ps` at `0`
has residue `1`). -/
lemma exists_analyticAt_jacobiPQ_s_sub_one_div {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    {p : JacobiLetter} (hp : p ≠ .s) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => jacobiPQ p .s z k - 1 / z) =ᶠ[𝓝[≠] 0] A := by
  have hreg := jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (q := .n) (by decide)
  set N₁ : ℂ → ℂ := fun z => jacobiPQ p .n z k
  have hN₁ : AnalyticAt ℂ N₁ 0 := by
    by_cases hpn : p = .n
    · subst hpn; simp only [N₁, jacobiPQ_self]; exact analyticAt_const
    · exact analyticAt_jacobiPQ hk hpn (by simpa using hreg)
  have hS₁ : AnalyticAt ℂ (fun z => jacobiSn z k) 0 :=
    analyticAt_jacobiPQ hk (p := .s) (q := .n) (by decide) (by simpa using hreg)
  have hn₁ : N₁ 0 = 1 := by
    simp only [N₁]
    rcases p with _ | _ | _ | _
    · exact absurd rfl hp
    · exact jacobiCn_zero hk
    · exact jacobiDn_zero hk
    · exact jacobiPQ_self _ _ _
  have hd₁ : HasDerivAt (fun z => jacobiSn z k) 1 0 := by
    have h := hasDerivAt_jacobiSn hk (z := 0) (by simpa using hreg)
    simpa only [jacobiCn_zero hk, jacobiDn_zero hk, mul_one] using h
  obtain ⟨A, hA, hev⟩ := exists_analyticAt_eq_div_sub_div_of_residue_eq (a := 1) (b := 1)
    (N₂ := fun _ => 1) (S₂ := fun z => z) hN₁ analyticAt_const hS₁ analyticAt_id
    (jacobiSn_zero hk) rfl hn₁ rfl hd₁ (hasDerivAt_id 0) one_ne_zero one_ne_zero (by ring)
  refine ⟨A, hA, ?_⟩
  have hfe : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiPQ p .s z k = N₁ z / jacobiSn z k := by
    filter_upwards [eventually_jacobiLetterTheta_ne_zero hk hreg] with z hzn
    simp only [N₁, jacobiSn]
    by_cases hpn : p = .n
    · subst hpn; rw [jacobiPQ_eq_one_div, jacobiPQ_self]
    · rw [jacobiPQ_eq_div (r := .n) hp hpn (by decide) hzn]
  filter_upwards [hev, nhdsWithin_le_nhds hfe] with z h1 h2
  rw [← h1, h2]; ring

/-- A point avoiding all `m + nτ` is off the lattice. -/
theorem not_mem_eisensteinSinLattice {τ t : ℂ} (h : ∀ m n : ℤ, t - m - n * τ ≠ 0) : t ∉
    eisensteinSinLattice τ := by
  rintro ⟨m, n, rfl⟩; exact h m n (by ring)

/-- DLMF 22.12.11 (outer series): `∑ₙ π/sin(π(t - nτ)) = 2K ns(2Kt)`. -/
theorem hasSum_pi_div_sin_jacobiNs {k : ℂ} (hk : k ∈ jacobiModulusDomain) {t : ℂ}
    (ht : t ∉ eisensteinSinLattice (jacobiTau k)) :
    HasSum (fun n : ℤ => π / sin (π * (t - n * jacobiTau k)))
      (2 * completeEllipticK k * jacobiNs (2 * completeEllipticK k * t) k) := by
  have h := (summable_eisensteinSinTerm (ε := 1) (Or.inl rfl) (jacobiTau_im_pos hk) t).hasSum
  have e : (∑' n : ℤ, eisensteinSinTerm 1 (jacobiTau k) n t) =
      2 * completeEllipticK k * jacobiNs (2 * completeEllipticK k * t) k :=
    (jacobiPQ_s_eq_eisensteinSinSeries hk (Or.inl ⟨rfl, rfl⟩) ht).symm
  rw [e] at h
  convert h using 2 with n
  simp [eisensteinSinTerm]

/-- DLMF 22.12.12 (outer series): `∑ₙ (-1)ⁿ π/sin(π(t - nτ)) = 2K ds(2Kt)`. -/
theorem hasSum_neg_one_zpow_pi_div_sin_jacobiDs {k : ℂ} (hk : k ∈ jacobiModulusDomain) {t : ℂ}
    (ht : t ∉ eisensteinSinLattice (jacobiTau k)) :
    HasSum (fun n : ℤ => (-1) ^ n * π / sin (π * (t - n * jacobiTau k)))
      (2 * completeEllipticK k * jacobiDs (2 * completeEllipticK k * t) k) := by
  have h := (summable_eisensteinSinTerm (ε := -1) (Or.inr rfl) (jacobiTau_im_pos hk) t).hasSum
  have e : (∑' n : ℤ, eisensteinSinTerm (-1) (jacobiTau k) n t) =
      2 * completeEllipticK k * jacobiDs (2 * completeEllipticK k * t) k :=
    (jacobiPQ_s_eq_eisensteinSinSeries hk (Or.inr ⟨rfl, rfl⟩) ht).symm
  rw [e] at h
  exact h

/-- The twisted alternating Mittag-Leffler expansion
`∑_{|m| ≤ M} (-1)^(m+n)/(w - m) → (-1)ⁿ π/sin(πw)`. -/
theorem tendsto_sum_Icc_neg_one_zpow_add_div_sub {w : ℂ} (hw : ∀ m : ℤ, w - m ≠ 0) (n : ℤ) :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ (m + n) / (w - m)) atTop
      (𝓝 ((-1) ^ n * π / sin (π * w))) := by
  have h := (tendsto_sum_Icc_neg_one_zpow_div_sub hw).const_mul ((-1 : ℂ) ^ n)
  rw [← mul_div_assoc] at h
  refine h.congr fun M => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zpow_add₀ (by norm_num)]; ring

/-! ### Fourier expansions: the double-series interchange -/

/-- `π / sin(πx)` as a geometric series in `exp(-πix)` for `Im x < 0`. -/
private lemma hasSum_pi_div_sin_of_im_neg {x : ℂ} (hx : x.im < 0) :
    HasSum (fun j : ℕ => 2 * π * I * cexp (-(π * I * (2 * j + 1) * x))) (π / sin (π * x)) := by
  set a := cexp (-(π * I * x))
  have ha : ‖a‖ < 1 := by
    rw [Complex.norm_exp]
    have : (-(π * I * x)).re = π * x.im := by simp [Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have ha2 : ‖a ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg a]
  have h1 : a ^ 2 ≠ 1 := fun h => by rw [h] at ha2; simp at ha2
  have hg := (hasSum_geometric_of_norm_lt_one ha2).mul_left (2 * π * I * a)
  have hsin : sin (π * x) = (a - a⁻¹) * I / 2 := by
    rw [Complex.sin, show a⁻¹ = cexp (π * x * I) by rw [← Complex.exp_neg]; ring_nf]
    simp only [a]; ring_nf
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  convert hg using 1
  · funext j
    rw [show -(π * I * (2 * (j : ℂ) + 1) * x) = (2 * j + 1 : ℕ) * (-(π * I * x)) by push_cast; ring,
      Complex.exp_nat_mul, ← pow_mul, pow_succ]
    ring
  · rw [hsin]
    have h2 : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring

/-- `π / sin(πx)` as a geometric series in `exp(πix)` for `Im x > 0`. -/
private lemma hasSum_pi_div_sin_of_im_pos {x : ℂ} (hx : 0 < x.im) :
    HasSum (fun j : ℕ => -(2 * π * I * cexp (π * I * (2 * j + 1) * x))) (π / sin (π * x)) := by
  have h := (hasSum_pi_div_sin_of_im_neg (x := -x) (by simpa using hx)).neg
  convert h using 1
  · funext j; ring_nf
  · rw [show π * -x = -(π * x) by ring, Complex.sin_neg, div_neg, neg_neg]

/-- Core double-series interchange for the Fourier expansions: if
`∑ₙ εⁿ (a π/sin(π(t-(n+c)τ)) + b π/sin(π(t+(n+c)τ))) = S` with `|Im t| < c Im τ`, then
`S = ∑ⱼ 2πi (a e^{-πimt} - b e^{πimt}) e^{πiτmc}/(1 - ε qᵐ)`, `m = 2j+1`, `q = e^{πiτ}`. -/
theorem hasSum_fourier_of_hasSum_pi_div_sin {ε τ t : ℂ} {c : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im)
    (ht : |t.im| < c * τ.im) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {S : ℂ}
    (hS : HasSum (fun n : ℕ => ε ^ n * (a * (π / sin (π * (t - (n + c) * τ))) +
      b * (π / sin (π * (t + (n + c) * τ))))) S) :
    HasSum (fun j : ℕ => 2 * π * I * (a * cexp (-(π * I * (2 * j + 1) * t)) -
      b * cexp (π * I * (2 * j + 1) * t)) * cexp (π * I * τ * (2 * j + 1) * c) /
        (1 - ε * cexp (π * I * τ) ^ (2 * j + 1))) S := by
  have hεn : ∀ n : ℕ, ‖ε ^ n‖ = 1 := fun n => by
    rcases hε with rfl | rfl <;> simp
  set f : ℕ × ℕ → ℂ := fun p => ε ^ p.1 * (2 * π * I * (a * cexp (-(π * I * (2 * p.2 + 1) * t)) -
      b * cexp (π * I * (2 * p.2 + 1) * t)) * cexp (π * I * τ * (2 * p.2 + 1) * (p.1 + c)))
    with hf
  -- norm bound
  set α : ℝ := π * |t.im| - π * c * τ.im
  set β : ℝ := π * τ.im
  have hα : α < 0 := by simp only [α]; nlinarith [Real.pi_pos]
  have hβ : 0 < β := by simp only [β]; nlinarith [Real.pi_pos]
  have hbound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ 4 * π * (Real.exp α ^ p.2 * Real.exp (-β) ^ p.1) := by
    rintro ⟨n, j⟩
    have e1 : ‖cexp (-(π * I * (2 * j + 1) * t))‖ ≤ Real.exp (π * (2 * j + 1) * |t.im|) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have : (-(π * I * (2 * (j : ℂ) + 1) * t)).re = π * (2 * j + 1) * t.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [this]; gcongr; exact le_abs_self _
    have e2 : ‖cexp (π * I * (2 * j + 1) * t)‖ ≤ Real.exp (π * (2 * j + 1) * |t.im|) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have : (π * I * (2 * (j : ℂ) + 1) * t).re = -(π * (2 * j + 1) * t.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [this]
      have := neg_abs_le t.im
      have : 0 ≤ π * (2 * (j : ℝ) + 1) := by positivity
      nlinarith
    have e3 : ‖cexp (π * I * τ * (2 * j + 1) * (n + c))‖ =
        Real.exp (-(π * τ.im * (2 * j + 1) * (n + c))) := by
      rw [Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.mul_im]
    have e4 : ‖a * cexp (-(π * I * (2 * j + 1) * t)) - b * cexp (π * I * (2 * j + 1) * t)‖ ≤
        2 * Real.exp (π * (2 * j + 1) * |t.im|) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have := mul_le_mul ha e1 (norm_nonneg _) zero_le_one
      have := mul_le_mul hb e2 (norm_nonneg _) zero_le_one
      linarith
    simp only [hf, norm_mul, hεn, one_mul, e3, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have key : Real.exp (π * (2 * j + 1) * |t.im|) *
        Real.exp (-(π * τ.im * (2 * j + 1) * (n + c))) ≤ Real.exp α ^ j * Real.exp (-β) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [α, β]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : 0 ≤ π * τ.im := by positivity
      have h2 : 0 ≤ π * c * τ.im - π * |t.im| := by linarith
      nlinarith [mul_nonneg (mul_nonneg h1 hn) hj, mul_nonneg h2 hj]
    have hp := Real.pi_pos
    calc 2 * π * ‖a * cexp (-(π * I * (2 * j + 1) * t)) - b * cexp (π * I * (2 * j + 1) * t)‖ *
          Real.exp (-(π * τ.im * (2 * j + 1) * (n + c)))
        ≤ 2 * π * (2 * Real.exp (π * (2 * j + 1) * |t.im|)) *
          Real.exp (-(π * τ.im * (2 * j + 1) * (n + c))) := by gcongr
      _ = 4 * π * (Real.exp (π * (2 * j + 1) * |t.im|) *
          Real.exp (-(π * τ.im * (2 * j + 1) * (n + c)))) := by ring
      _ ≤ _ := by gcongr
  have hsum : Summable fun p : ℕ × ℕ => 4 * π * (Real.exp α ^ p.2 * Real.exp (-β) ^ p.1) := by
    refine Summable.mul_left _ ?_
    have h1 : Summable fun j : ℕ => Real.exp α ^ j :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hα)
    have h2 : Summable fun n : ℕ => Real.exp (-β) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have := summable_mul_of_summable_norm (f := fun n : ℕ => Real.exp (-β) ^ n)
      (g := fun j : ℕ => Real.exp α ^ j) (by simpa using h2) (by simpa using h1)
    convert this using 2 with p; ring
  have hfs : Summable f := Summable.of_norm_bounded hsum hbound
  -- fibres in `n`
  have hfn : ∀ n : ℕ, HasSum (fun j => f (n, j)) (ε ^ n * (a * (π / sin (π * (t - (n + c) * τ))) +
      b * (π / sin (π * (t + (n + c) * τ))))) := by
    intro n
    have hm : (t - (n + c) * τ).im < 0 := by
      have : (t - ((n : ℂ) + c) * τ).im = t.im - (n + c) * τ.im := by simp
      rw [this]; have := le_abs_self t.im
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hτ.le]
    have hp : 0 < (t + (n + c) * τ).im := by
      have : (t + ((n : ℂ) + c) * τ).im = t.im + (n + c) * τ.im := by simp
      rw [this]; have := neg_abs_le t.im
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hτ.le]
    have h := (((hasSum_pi_div_sin_of_im_neg hm).mul_left a).add
      ((hasSum_pi_div_sin_of_im_pos hp).mul_left b)).mul_left (ε ^ n)
    convert h using 1
    funext j
    simp only [hf]
    have ex1 : cexp (-(π * I * (2 * j + 1) * (t - (n + c) * τ))) =
        cexp (-(π * I * (2 * j + 1) * t)) * cexp (π * I * τ * (2 * j + 1) * (n + c)) := by
      rw [← Complex.exp_add]; ring_nf
    have ex2 : cexp (π * I * (2 * j + 1) * (t + (n + c) * τ)) =
        cexp (π * I * (2 * j + 1) * t) * cexp (π * I * τ * (2 * j + 1) * (n + c)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [ex1, ex2]; ring
  -- fibres in `j`
  have hfj : ∀ j : ℕ, HasSum (fun n => f (n, j)) (2 * π * I * (a * cexp (-(π * I * (2 * j + 1) *
      t)) - b * cexp (π * I * (2 * j + 1) * t)) * cexp (π * I * τ * (2 * j + 1) * c) /
        (1 - ε * cexp (π * I * τ) ^ (2 * j + 1))) := by
    intro j
    set Q := cexp (π * I * τ) ^ (2 * j + 1)
    have hQ : ‖ε * Q‖ < 1 := by
      rw [norm_mul, show ‖ε‖ = 1 by simpa using hεn 1, one_mul, norm_pow, Complex.norm_exp]
      have : (π * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re, Complex.mul_im]
      rw [this]
      exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have hg := (hasSum_geometric_of_norm_lt_one hQ).mul_left
      (2 * π * I * (a * cexp (-(π * I * (2 * j + 1) * t)) - b * cexp (π * I * (2 * j + 1) * t)) *
        cexp (π * I * τ * (2 * j + 1) * c))
    convert hg using 1
    · funext n
      simp only [hf, Q]
      have : cexp (π * I * τ * (2 * j + 1) * (n + c)) =
          cexp (π * I * τ * (2 * j + 1) * c) * (cexp (π * I * τ) ^ (2 * j + 1)) ^ n := by
        rw [← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf
      rw [this, mul_pow]; ring
    · rw [div_eq_mul_inv]
  have h1 := hfs.hasSum.prod_fiberwise hfn
  have hS' := h1.unique hS
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hfs.hasSum).prod_fiberwise
    (g := fun j : ℕ => _) fun j => hfj j
  rw [hS'] at h2
  exact h2

/-- `e^{-πimt} - e^{πimt} = -2i sin(m πt)`. -/
theorem exp_neg_sub_exp_eq_neg_two_mul_I_mul_sin (m t : ℂ) :
    cexp (-(π * I * m * t)) - cexp (π * I * m * t) = -2 * I * sin (m * (π * t)) := by
  rw [Complex.sin]
  ring_nf
  rw [Complex.I_sq]; ring_nf

/-- `e^{-πimt} + e^{πimt} = 2 cos(m πt)`. -/
theorem exp_neg_add_exp_eq_two_mul_cos (m t : ℂ) :
    cexp (-(π * I * m * t)) + cexp (π * I * m * t) = 2 * cos (m * (π * t)) := by
  rw [Complex.cos]
  ring_nf

/-- The nome is `q = e^{πiτ}`. -/
theorem jacobiNome_eq_exp_jacobiTau {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiNome k = cexp (π * I * jacobiTau k) := by
  have := completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk
  rw [jacobiNome, jacobiTau]
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

/-- `ζ = π t` for `z = 2Kt`. -/
theorem jacobiThetaArgument_two_mul_completeEllipticK_mul {k : ℂ}
    (hk : k ∈ jacobiModulusDomain) (t : ℂ) :
    jacobiThetaArgument (2 * completeEllipticK k * t) k = π * t := by
  have := completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk
  rw [jacobiThetaArgument]; field_simp

/-- The strip condition `‖q‖ e^{c'|Im ζ|} < 1` in terms of `t`. -/
theorem abs_im_lt_of_norm_jacobiNome_mul_exp_lt {k : ℂ} (hk : k ∈ jacobiModulusDomain) {t : ℂ}
    {c : ℝ} (hc : 0 < c)
    (h : ‖jacobiNome k‖ *
        Real.exp (c * |(jacobiThetaArgument (2 * completeEllipticK k * t) k).im|) < 1) :
    |t.im| < 1 / c * (jacobiTau k).im := by
  rw [jacobiNome_eq_exp_jacobiTau hk, Complex.norm_exp,
      jacobiThetaArgument_two_mul_completeEllipticK_mul hk,
      ← Real.exp_add, Real.exp_lt_one_iff] at h
  have e1 : (π * I * jacobiTau k).re = -(π * (jacobiTau k).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have e2 : (π * t).im = π * t.im := by simp
  rw [e1, e2, abs_mul, abs_of_pos Real.pi_pos] at h
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hc]
  nlinarith [Real.pi_pos]

/-- The `ℕ`-pairing `n ↔ -n` of a `ℤ`-indexed sum, without the `n = 0` term. -/
theorem hasSum_nat_add_neg_succ_of_hasSum {F : ℤ → ℂ} {S : ℂ} (h : HasSum F S) :
    HasSum (fun n : ℕ => F ((n : ℤ) + 1) + F (-((n : ℤ) + 1))) (S - F 0) := by
  have h2 := h.nat_add_neg
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  convert h3 using 1
  · funext n; push_cast; ring_nf
  · simp

/-- `k' ≠ 0` on `jacobiModulusDomain`. -/
theorem jacobiComodulus_ne_zero {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiComodulus k ≠ 0 := by
  rw [jacobiComodulus]
  intro h
  rw [Complex.cpow_eq_zero_iff] at h
  have h1 : (k - 1) * (k + 1) = 0 := by linear_combination -h.1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have : k = 1 := by linear_combination h2
    have := hk.2; simp_all
  · have e : k = -1 := by linear_combination h2
    have h3 := hk.1; rw [e] at h3; norm_num at h3

/-- The strip `|Im t| < Im τ/2` avoids the half-shifted lattice. -/
theorem sub_intCast_sub_half_mul_ne_zero {τ t : ℂ} (hτ : 0 < τ.im)
    (hs : |t.im| < 1 / 2 * τ.im) (n m : ℤ) :
    t - m - (n + 1 / 2) * τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  have e : t.im = (n + 1 / 2) * τ.im := by linarith
  rw [e, abs_mul, abs_of_pos hτ] at hs
  have hn : |(n : ℝ) + 1 / 2| < 1 / 2 := by nlinarith
  rw [abs_lt] at hn
  have h1 : (-1 : ℝ) < n := by linarith
  have h2 : (n : ℝ) < 0 := by linarith
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (0 : ℤ) := by exact_mod_cast h2
  omega

/-- `sin(A + jπ) = (-1)ʲ sin A` and `cos(A + jπ) = (-1)ʲ cos A`. -/
lemma sin_cos_add_nat_mul_pi (A : ℂ) (j : ℕ) :
    sin (A + j * π) = (-1) ^ j * sin A ∧ cos (A + j * π) = (-1) ^ j * cos A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show A + ((j + 1 : ℕ) : ℂ) * π = (A + j * π) + π by push_cast; ring, Complex.sin_add_pi,
      Complex.cos_add_pi, ih.1, ih.2, pow_succ]
    constructor <;> ring

/-- `sin(m(x + π/2)) = (-1)ʲ cos(mx)` for `m = 2j+1`. -/
theorem sin_odd_mul_add_pi_div_two (j : ℕ) (x : ℂ) :
    sin ((2 * j + 1) * (x + π / 2)) = (-1) ^ j * cos ((2 * j + 1) * x) := by
  rw [show (2 * (j : ℂ) + 1) * (x + π / 2) = ((2 * j + 1) * x + π / 2) + j * π by ring,
    (sin_cos_add_nat_mul_pi _ j).1, Complex.sin_add_pi_div_two]

/-- `cos(m(x + π/2)) = -(-1)ʲ sin(mx)` for `m = 2j+1`. -/
theorem cos_odd_mul_add_pi_div_two (j : ℕ) (x : ℂ) :
    cos ((2 * j + 1) * (x + π / 2)) = -((-1) ^ j * sin ((2 * j + 1) * x)) := by
  rw [show (2 * (j : ℂ) + 1) * (x + π / 2) = ((2 * j + 1) * x + π / 2) + j * π by ring,
    (sin_cos_add_nat_mul_pi _ j).2, Complex.cos_add_pi_div_two]; ring

/-- `ζ(z + K) = ζ + π/2`. -/
theorem jacobiThetaArgument_add_completeEllipticK {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiThetaArgument (z + completeEllipticK k) k = jacobiThetaArgument z k + π / 2 := by
  have := completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiThetaArgument]; field_simp

end DLMF.JacobiElliptic
