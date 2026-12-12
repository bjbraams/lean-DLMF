/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.Floquet.EigenvalueData
import all DLMF.Mathieu.Hill.SobolevModes
import all DLMF.Mathieu.Hill.SobolevOperator
import DLMFMathlib.Analysis.ODE.SturmSpectrum
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Completeness of the Hill eigenfunctions

The inverse of the shifted periodic operator is compact and self-adjoint. Each eigenvector of
that inverse is a classical full-period Hill solution. The two half-period multipliers cannot
occur at the same eigenvalue. For each eigenvalue the multiplicity block of the enumeration
supplies enough members of an orthonormal Hill family to span its eigenspace.
-/

noncomputable section

open Complex MeasureTheory Set TauCeti CircleSobolev Module.End
open scoped Real InnerProductSpace ComplexConjugate

namespace DLMF.Mathieu

local instance : Fact (0 < hillPeriod) := ⟨by unfold hillPeriod; positivity⟩

/-- A continuous real periodic solution lifted to a complex-valued circle function. -/
private def hillRealLoop {f : ℝ → ℝ} (hf : Continuous (fun x => (f x : ℂ)))
    (hp : Function.Periodic f hillPeriod) : C(AddCircle hillPeriod, ℂ) :=
  hillLoop hf (fun x => congrArg Complex.ofReal (hp x))

/-- Evaluating the real loop recovers the original real value in ℂ. -/
private theorem hillRealLoop_coe {f : ℝ → ℝ} (hf : Continuous (fun x => (f x : ℂ)))
    (hp : Function.Periodic f hillPeriod) (x : ℝ) :
    hillRealLoop hf hp (x : AddCircle hillPeriod) = f x := hillLoop_coe _ _ _

/-- The inner product of real loops is the normalized real interval pairing. -/
private theorem inner_of_realHillLoops {f g : ℝ → ℝ}
    (hf : Continuous (fun x => (f x : ℂ))) (hg : Continuous (fun x => (g x : ℂ)))
    (pf : Function.Periodic f hillPeriod) (pg : Function.Periodic g hillPeriod) :
    ⟪ofContinuousMap hillPeriod (hillRealLoop hf pf),
      ofContinuousMap hillPeriod (hillRealLoop hg pg)⟫_ℂ = (hillIntervalPairing f g : ℂ) := by
  rw [inner_ofContinuousMap, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage hillPeriod 0, zero_add]
  have he : (∫ x in (0 : ℝ)..hillPeriod,
      ⟪hillRealLoop hf pf (x : AddCircle hillPeriod), hillRealLoop hg pg x⟫_ℂ) =
      ∫ x in (0 : ℝ)..hillPeriod, (↑(f x * g x) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [hillRealLoop_coe, hillRealLoop_coe]
    simp [RCLike.inner_apply, mul_comm]
  rw [he, intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  simp only [hillIntervalPairing, hillPeriod, inv_eq_one_div]

/-- The continuous circle representative of a selected eigenfunction. -/
private def hillEigenLoop {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ} (hw : IsHillEigenfunctionFamily Q w)
    (m : ℕ) : C(AddCircle hillPeriod, ℂ) :=
  hillRealLoop (hw.1 m).1.differentiable.continuous (hw.1 m).2

/-- The L² class of the selected circle eigenfunction. -/
private def hillEigenL2 {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hw : IsHillEigenfunctionFamily Q w) (m : ℕ) : HillSobolev 0 :=
  ofContinuousMap hillPeriod (hillEigenLoop hw m)

/-- The selected Hill modes are orthonormal in circle L². -/
private theorem hillEigenL2_orthonormal {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hw : IsHillEigenfunctionFamily Q w) : Orthonormal ℂ (hillEigenL2 hw) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [hillEigenL2, hillEigenL2, hillEigenLoop, hillEigenLoop, inner_of_realHillLoops]
  rw [show hillIntervalPairing (w m) (w n) = if m = n then 1 else 0 from hw.2 m n]
  split_ifs <;> simp

/-- A solution with multiplier ±1 has period 2π. -/
private theorem periodic_of_mem_hillMultiplier {Q : ℝ → ℝ} {lam : ℂ} {b : Bool}
    {u : ℝ → ℂ} (hu : u ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (hillSign b)) :
    Function.Periodic u hillPeriod := by
  intro x
  rw [show x + hillPeriod = x + π + π by unfold hillPeriod; ring, hu.2, hu.2]
  rcases hillSign_cases_complex b with h | h <;> simp [h]

/-- The complex multiplier determines the periodicity flag. -/
private theorem injective_hillSign_complex : Function.Injective (fun b => (hillSign b : ℂ)) := by
  intro b c h
  cases b <;> cases c <;> first | rfl | norm_num [hillSign] at h

/-- At a counting threshold the discriminant equals twice the selected sign. -/
private theorem hillDiscriminant_value {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (p : Bool × ℕ) :
    hillDiscriminant (fun x => (Q x : ℂ)) (hillValue Q p) = 2 * (hillSign p.1 : ℂ) :=
  (hillEigenCount_threshold_spec hQ (hillSign_cases_complex p.1)).2.1 p.2

/-- A full-period mode has one of the two allowed half-period multipliers. -/
private theorem exists_mem_hillMultiplier_of_periodic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {lam : ℂ} {u : ℝ → ℂ}
    (hu : IsHillSolution (fun x => (Q x : ℂ)) lam u) (hp : Function.Periodic u hillPeriod) :
    ∃ b : Bool, u ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (hillSign b) := by
  let Au (x : ℝ) := u (x + π)
  have hAu := hu.comp_add_pi hQ.periodic
  have hshift (x : ℝ) : Au (x + π) = u x := by
    change u (x + π + π) = u x
    rw [show x + π + π = x + hillPeriod by unfold hillPeriod; ring]
    exact hp x
  have hp' : u + Au ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam 1 := by
    refine ⟨hu.add hAu, fun x => ?_⟩
    change Au x + Au (x + π) = 1 * (u x + Au x)
    rw [hshift, one_mul, add_comm]
  have hm' : u - Au ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (-1) := by
    refine ⟨by simpa only [sub_eq_add_neg, neg_one_smul] using hu.add (hAu.const_smul (-1)),
      fun x => ?_⟩
    change Au x - Au (x + π) = -1 * (u x - Au x)
    rw [hshift]
    ring
  by_cases hz : u + Au = 0
  · refine ⟨true, hu, fun x => ?_⟩
    have he := congrFun hz x
    change u x + Au x = 0 at he
    change Au x = (hillSign true : ℂ) * u x
    norm_num [hillSign]
    linear_combination he
  · have hΔ := (hillMultiplierSolutions_ne_bot_iff_discriminant hQ (Or.inl rfl)).mp
      ((Submodule.ne_bot_iff _).mpr ⟨u + Au, hp', hz⟩)
    have hz' : u - Au = 0 := by
      by_contra hn
      have hΔ' := (hillMultiplierSolutions_ne_bot_iff_discriminant hQ (Or.inr rfl)).mp
        ((Submodule.ne_bot_iff _).mpr ⟨u - Au, hm', hn⟩)
      have he := hΔ.symm.trans hΔ'
      norm_num at he
    refine ⟨false, hu, fun x => ?_⟩
    have he := congrFun hz' x
    change u x - Au x = 0 at he
    change Au x = (hillSign false : ℂ) * u x
    simpa [hillSign] using (sub_eq_zero.mp he).symm

/-- The selected eigenloop belongs to its prescribed multiplier space. -/
private theorem hillEigen_mem_multiplier {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w) (m : ℕ) :
    (fun x => (w m x : ℂ)) ∈ hillMultiplierSolutions (fun x => (Q x : ℂ))
      (hillEigenvalueHat Q m) (hillSign (hillHatIndex m).1) := by
  have hne : (fun x => (w m x : ℂ)) ≠ 0 := by
    intro h
    have he : w m = 0 := funext fun x => Complex.ofReal_injective (congrFun h x)
    have ha := hw.2 m m
    simp [he] at ha
  obtain ⟨b, hb⟩ := exists_mem_hillMultiplier_of_periodic hQ (hw.1 m).1
    (fun x => congrArg Complex.ofReal ((hw.1 m).2 x))
  have hd := (hillMultiplierSolutions_ne_bot_iff_discriminant hQ (hillSign_cases_complex b)).mp
    ((Submodule.ne_bot_iff _).mpr ⟨_, hb, hne⟩)
  rw [hillEigenvalueHat_eq_value, hillDiscriminant_value hQ] at hd
  have he : (hillHatIndex m).1 = b := injective_hillSign_complex
    (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hd)
  rwa [he]

/-- The inverse of the periodic/antiperiodic indexing in `hillEigenvalueHat`. -/
private def hillHatPlace : Bool × ℕ → ℕ
  | (true, n) => 4 * (n / 2) + n % 2 + 1
  | (false, n) => if n = 0 then 0 else 4 * ((n - 1) / 2) + (n - 1) % 2 + 3

/-- The combined index inverts the position map. -/
private theorem hillHatIndex_place (p : Bool × ℕ) : hillHatIndex (hillHatPlace p) = p := by
  rcases p with ⟨b, n⟩
  cases b
  · by_cases hn : n = 0
    · subst n
      rfl
    let m := 4 * ((n - 1) / 2) + (n - 1) % 2 + 3
    have hm : m ≠ 0 := by dsimp only [m]; omega
    have hrem : (m - 1) % 4 = (n - 1) % 2 + 2 := by dsimp only [m]; omega
    have hquo : (m - 1) / 4 = (n - 1) / 2 := by dsimp only [m]; omega
    have hge : ¬(m - 1) % 4 < 2 := by omega
    have hp : hillHatPlace (false, n) = m := by simp only [hillHatPlace, ite_eq_right hn, m]
    rw [hp, hillHatIndex, ite_eq_right hm, ite_eq_right hge, hrem, hquo]
    congr 1
    omega
  · let m := 4 * (n / 2) + n % 2 + 1
    have hm : m ≠ 0 := by dsimp only [m]; omega
    have hrem : (m - 1) % 4 = n % 2 := by dsimp only [m]; omega
    have hquo : (m - 1) / 4 = n / 2 := by dsimp only [m]; omega
    have hlt : (m - 1) % 4 < 2 := by omega
    change hillHatIndex m = (true, n)
    rw [hillHatIndex, ite_eq_right hm, ite_eq_left hlt, hrem, hquo]
    congr 1
    omega

/-- The combined mode number for a given position in a multiplicity block. -/
private def hillBlockModeNumber (Q : ℝ → ℝ) (t : ℝ) (b : Bool)
    (i : Fin (hillEigenMultiplicity Q (hillSign b) t)) : ℕ :=
  hillHatPlace (b, (∑ᶠ x ∈ Iio t, hillEigenMultiplicity Q (hillSign b) x) + i.val)

/-- Every mode in a multiplicity block carries the same multiplier. -/
private theorem hillBlockModeNumber_sign (Q : ℝ → ℝ) (t : ℝ) (b : Bool)
    (i : Fin (hillEigenMultiplicity Q (hillSign b) t)) :
    (hillHatIndex (hillBlockModeNumber Q t b i)).1 = b := by
  rw [hillBlockModeNumber, hillHatIndex_place]

/-- Distinct positions in a multiplicity block give distinct mode numbers. -/
private theorem injective_hillBlockModeNumber (Q : ℝ → ℝ) (t : ℝ) (b : Bool) :
    Function.Injective (hillBlockModeNumber Q t b) := by
  intro i j h
  have he := congrArg hillHatIndex h
  rw [hillBlockModeNumber, hillBlockModeNumber, hillHatIndex_place, hillHatIndex_place] at he
  exact Fin.ext (Nat.add_left_cancel (congrArg Prod.snd he))

/-- The combined eigenvalue is constant throughout a multiplicity block. -/
private theorem hillEigenvalueHat_blockModeNumber {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t : ℝ) (b : Bool)
    (i : Fin (hillEigenMultiplicity Q (hillSign b) t)) :
    hillEigenvalueHat Q (hillBlockModeNumber Q t b i) = t := by
  rw [hillEigenvalueHat_eq_value, hillBlockModeNumber, hillHatIndex_place]
  let s := (hillSign b : ℂ)
  let before := ∑ᶠ x ∈ Iio t, hillEigenMultiplicity Q s x
  obtain ⟨hinf, hfin⟩ := hillDiscriminant_levelSet_infinite_finite_Iic hQ (hillSign_cases_complex b)
  have he := support_hillEigenMultiplicity hQ (hillSign_cases_complex b)
  change sInf {u : ℝ | (before + i.val) + 1 ≤ hillEigenCount Q s u} = t
  exact ODE.finsum_threshold_eq_of_index_bounds (w := hillEigenMultiplicity Q s)
    (fun u => by rw [he]; exact (hfin u).subset fun _ hx => ⟨hx.2, hx.1⟩)
    (he ▸ hinf) (Nat.le_add_right before i.val) (Nat.add_lt_add_left i.isLt before)

/-- Embedding the space of multiplier solutions into circle L². -/
private def hillMultiplierL2 {Q : ℝ → ℝ} (t : ℝ) (b : Bool) :
    hillMultiplierSolutions (fun x => (Q x : ℂ)) t (hillSign b) →ₗ[ℂ] HillSobolev 0 :=
  (ofContinuousMap hillPeriod).toLinearMap.comp (show
    hillMultiplierSolutions (fun x => (Q x : ℂ)) t (hillSign b) →ₗ[ℂ]
      C(AddCircle hillPeriod, ℂ) from
    { toFun := fun u =>
        hillLoop u.2.1.differentiable.continuous (periodic_of_mem_hillMultiplier u.2)
      map_add' := fun u v => by
        apply ContinuousMap.ext
        intro y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        change hillLoop _ _ (x : AddCircle hillPeriod) = hillLoop _ _ x + hillLoop _ _ x
        simp only [hillLoop_coe]
        rfl
      map_smul' := fun c u => by
        apply ContinuousMap.ext
        intro y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        change hillLoop _ _ (x : AddCircle hillPeriod) = c • hillLoop _ _ x
        simp only [hillLoop_coe]
        rfl })

/-- The Hill family spans each half-period multiplier eigenspace. -/
private theorem hillMultiplierL2_mem_span {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (t : ℝ) (b : Bool) (u : hillMultiplierSolutions (fun x => (Q x : ℂ)) t (hillSign b)) :
    hillMultiplierL2 t b u ∈ Submodule.span ℂ (range (hillEigenL2 hw)) := by
  let M := hillMultiplierSolutions (fun x => (Q x : ℂ)) t (hillSign b)
  let _ := finite_hillMultiplierSolutions hQ.continuous (t : ℂ) (hillSign b)
  let d := hillEigenMultiplicity Q (hillSign b) t
  let k := hillBlockModeNumber Q t b
  let z (i : Fin d) : M := ⟨fun x => (w (k i) x : ℂ), by
    have hmem := hillEigen_mem_multiplier hQ hw (k i)
    rw [hillEigenvalueHat_blockModeNumber hQ t b i, hillBlockModeNumber_sign Q t b i] at hmem
    exact hmem⟩
  let L : M →ₗ[ℂ] HillSobolev 0 := hillMultiplierL2 t b
  have hz : L ∘ z = hillEigenL2 hw ∘ k := rfl
  have hli : LinearIndependent ℂ z := LinearIndependent.of_comp L (hz ▸
    (hillEigenL2_orthonormal hw).linearIndependent.comp k (injective_hillBlockModeNumber Q t b))
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by exact Fintype.card_fin d)
  have hu : u ∈ (Submodule.span ℂ (range z) : Submodule ℂ M) := by rw [hsp]; trivial
  have hLu := Submodule.mem_map_of_mem (f := L) hu
  rw [Submodule.map_span, ← range_comp, hz] at hLu
  exact Submodule.span_mono (range_comp_subset_range _ _) hLu

/-- Agreement of the real-line lifts determines the circle loops. -/
private theorem hillLoop_eq_of_coe_eq (F : C(AddCircle hillPeriod, ℂ)) {u : ℝ → ℂ}
    (hu : Continuous u) (hp : Function.Periodic u hillPeriod) (he : ∀ x : ℝ, F x = u x) :
    hillLoop hu hp = F := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact (hillLoop_coe hu hp x).trans (he x).symm

/-- Every Hill eigensolution lies in the span of the selected eigenloops. -/
private theorem mem_span_hillEigenL2_of_hillSolution {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w) {lam : ℂ}
    {u : ℝ → ℂ} (hu : IsHillSolution (fun x => (Q x : ℂ)) lam u)
    (hp : Function.Periodic u hillPeriod) :
    ofContinuousMap hillPeriod (hillLoop hu.differentiable.continuous hp) ∈
      Submodule.span ℂ (range (hillEigenL2 hw)) := by
  by_cases hn : u = 0
  · have he : hillLoop hu.differentiable.continuous hp = 0 :=
      hillLoop_eq_of_coe_eq 0 _ _ (fun x => (congrFun hn x).symm)
    rw [he, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨b, hb⟩ := exists_mem_hillMultiplier_of_periodic hQ hu hp
  have hM : hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (hillSign b) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨u, hb, hn⟩
  obtain ⟨n, ht⟩ := ((hillEigenCount_threshold_spec hQ (hillSign_cases_complex b)).2.2.1 lam).mp hM
  change lam = (hillValue Q (b, n) : ℂ) at ht
  rw [ht] at hb
  exact hillMultiplierL2_mem_span hQ hw (hillValue Q (b, n)) b ⟨u, hb⟩

/-- Every relevant compact inverse eigenvector lies in the span of the Hill modes. -/
private theorem mem_span_hillEigenL2_of_compactInverse_eigenvector {Q : ℝ → ℝ}
    {w : ℕ → ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (hw : IsHillEigenfunctionFamily Q w) {a : HillSobolev 0} {z : ℂ} (hz : z ≠ 0)
    (ha : hillCompactInverse (hillPotentialLoop hQ) a = z • a) :
    a ∈ Submodule.span ℂ (range (hillEigenL2 hw)) := by
  let P := hillPotentialLoop hQ
  let x := z⁻¹ • hillResolvent P a
  have hx : hillSobolevL2Inclusion x = a := by
    rw [show x = z⁻¹ • hillResolvent P a from rfl, map_smul]
    change z⁻¹ • hillCompactInverse P a = a
    rw [ha, smul_smul, inv_mul_cancel₀ hz, one_smul]
  let lam := z⁻¹ - (hillShift P : ℂ)
  have hs : hillShiftedOperator P x = ((hillShift P : ℂ) + lam) • hillSobolevL2Inclusion x := by
    rw [hx, show x = z⁻¹ • hillResolvent P a from rfl, map_smul, hillShiftedOperator_resolvent]
    rw [show (hillShift P : ℂ) + lam = z⁻¹ by dsimp only [lam]; ring]
  have hu := isHillSolution_of_shiftedOperator_apply hQ x hs
  have hp := hillQuotientLoop_periodic (hillSobolevToLoop x)
  have hm := mem_span_hillEigenL2_of_hillSolution hQ hw hu hp
  rw [hillLoop_eq_of_coe_eq (hillSobolevToLoop x) _ _ (fun _ => rfl),
    ofContinuousMap_toContinuousMap, hx] at hm
  exact hm

/-- The selected Hill eigenfunctions form a complete orthonormal basis. -/
private theorem exists_hillEigenbasis {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w) :
    ∃ B : HilbertBasis ℕ ℂ (HillSobolev 0), ⇑B = hillEigenL2 hw := by
  let P := hillPotentialLoop hQ
  let K := hillCompactInverse P
  have hker : LinearMap.ker (K : HillSobolev 0 →ₗ[ℂ] HillSobolev 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (injective_hillCompactInverse P)
  obtain ⟨s, B, l, hb, hl, he⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (hillCompactInverse_isCompact P)
      (hillCompactInverse_symmetric (hillPotentialLoop_real hQ)) hker
  have hle : Submodule.span ℂ (range B) ≤ Submodule.span ℂ (range (hillEigenL2 hw)) := by
    apply Submodule.span_le.mpr
    rintro a ⟨i, rfl⟩
    rw [show B i = (i : HillSobolev 0) from congrFun hb i]
    exact mem_span_hillEigenL2_of_compactInverse_eigenvector hQ hw (hl i)
      (mem_eigenspace_iff.mp (he i).1)
  have htop : ⊤ ≤ (Submodule.span ℂ (range (hillEigenL2 hw))).topologicalClosure :=
    B.dense_span ▸ Submodule.topologicalClosure_mono hle
  exact ⟨HilbertBasis.mk (hillEigenL2_orthonormal hw) htop, HilbertBasis.coe_mk _ _⟩

end DLMF.Mathieu
