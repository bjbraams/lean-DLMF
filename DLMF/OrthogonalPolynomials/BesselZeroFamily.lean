/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.DiniZeros
import DLMF.Bessel.PositiveZeroSequence
import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration
import DLMF.Bessel.LargeOrder
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.WronskianZeros
import DLMF.Bessel.OriginAsymptotics
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.Complex.RealDeriv
import DLMF.OrthogonalPolynomials.JacobiZeroAngles
import DLMF.OrthogonalPolynomials.JacobiBesselZeroLimit
import DLMF.Bessel.Zeros
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE

/-!
# Monotonicity of the positive Bessel zeros in the order

Olver, *Asymptotics and Special Functions*, Chapter 7, Theorems 6.3–6.4, p. 246: the positive
zeros of `J_ν` form a complete ordered family, `C1` and strictly increasing in `ν > -1`.
Complete Jacobi zero angles and their indexed Bessel limit supply monotonicity throughout
orders greater than `-1`; analyticity of the normalized kernel rules out a constant interval.
-/

public noncomputable section

open Complex Set Filter Metric DLMF.Bessel
open scoped Topology ContDiff

namespace DLMF.OrthogonalPolynomials

/-- The normalized Bessel kernel `₀F̃₁(; ν + 1; -(z/2)²)`; for `x > 0`,
`J_ν(x) = (x/2)^ν` times this kernel. -/
private def zeroKernel (ν z : ℂ) : ℂ :=
  regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-((z / 2) ^ 2))

/-- The normalized kernel is real on the real axis. -/
private theorem zeroKernel_ofReal (ν x : ℝ) : zeroKernel ν x = ((zeroKernel ν x).re : ℂ) := by
  have h := regularized0F1_ofReal_eq_re (ν + 1) (-((x / 2) ^ 2))
  simpa only [zeroKernel, ofReal_add, ofReal_one, ofReal_neg, ofReal_pow, ofReal_div,
    ofReal_ofNat] using h

/-- For `x > 0` the real kernel vanishes exactly at the zeros of `J_ν`. -/
private theorem zeroKernel_re_eq_zero_iff (ν x : ℝ) (hx : 0 < x) :
    (zeroKernel ν x).re = 0 ↔ besselJ ν x = 0 := by
  have hP : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero))
  rw [besselJ_eq_regularized,
    show -((x : ℂ) ^ 2 / 4) = -(((x : ℂ) / 2) ^ 2) by ring]
  have hG : (zeroKernel ν x).re = 0 ↔ zeroKernel ν x = 0 := by
    rw [← ofReal_eq_zero, ← zeroKernel_ofReal]
  exact hG.trans (mul_eq_zero_iff_left hP).symm

/-- The positive zeros of `J_ν` in increasing order, with their completeness. -/
private theorem nthLeast_zeroKernel_spec (ν : ℝ) :
    StrictMono (Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0}) ∧
      Tendsto (Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0}) atTop atTop ∧
      (∀ n : ℕ, 0 < Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0} n ∧
        besselJ ν (Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0} n : ℝ) = 0) ∧
      ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔
        ∃ n : ℕ, Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0} n = x := by
  obtain ⟨z, hz, hzlim, hzroot, hzrange⟩ := exists_strictMono_besselJ_positive_zeros ν
  have hset : {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0} = range z := by
    ext x
    constructor
    · rintro ⟨hx, hzero⟩
      exact (hzrange x).mp ⟨hx, (zeroKernel_re_eq_zero_iff ν x hx).mp hzero⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(hzroot n).1, (zeroKernel_re_eq_zero_iff ν (z n) (hzroot n).1).mpr (hzroot n).2⟩
  have heq : Set.nthLeast {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0} = z := by
    funext n
    rw [hset]
    exact hz.nthLeast_range n
  rw [heq]
  exact ⟨hz, hzlim, hzroot, hzrange⟩

/-- The real kernel is jointly `C¹` in order and argument, through the Dini normalization. -/
private theorem contDiff_zeroKernel_re :
    ContDiff ℝ 1 (Function.uncurry fun ν x : ℝ => (zeroKernel ν x).re) := by
  have hident (ν x : ℝ) : zeroKernel ν x = diniNormalized ν 1 x - diniNormalized ν 0 x := by
    dsimp only [zeroKernel]
    rw [diniNormalized_def, diniNormalized_def]
    simp only [ofReal_one, ofReal_zero]
    ring
  have heq : (Function.uncurry fun ν x : ℝ => (zeroKernel ν x).re) = (fun p : ℝ × ℝ =>
      (diniNormalized p.1 1 p.2).re - (diniNormalized p.1 0 p.2).re) := by
    funext p
    dsimp only [Function.uncurry]
    rw [hident]
    exact sub_re _ _
  rw [heq]
  exact (Real.contDiff_diniNormalized 1 1).sub (Real.contDiff_diniNormalized 0 1)

/-- The kernel is nonzero at the origin for orders greater than `-1`. -/
private theorem zeroKernel_zero_ne_zero (ν : ℝ) (hν : -1 < ν) : zeroKernel ν 0 ≠ 0 := by
  have hΓ : Gamma ((ν : ℂ) + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, ofReal_re, one_re]
    linarith [hν])
  simpa [zeroKernel, regularizedHGFun_zero, regularizedHGFunCoeff_empty,
    -Multiset.empty_eq_zero] using inv_ne_zero hΓ

/-- The real zeros of the kernel are simple. -/
private theorem deriv_zeroKernel_re_ne_zero (ν : ℝ) (hν : ν ∈ Ioi (-1 : ℝ)) (x : ℝ)
    (hzero : (zeroKernel ν x).re = 0) :
    deriv (fun t : ℝ => (zeroKernel ν t).re) x ≠ 0 := by
  have hz : zeroKernel ν x = 0 := by rw [zeroKernel_ofReal, hzero, ofReal_zero]
  have hx : (x : ℂ) ≠ 0 := by
    intro hxzero
    apply zeroKernel_zero_ne_zero ν hν
    simpa only [hxzero] using hz
  have hdne : deriv (zeroKernel ν) (x : ℂ) ≠ 0 :=
    deriv_normalized_besselJ_ne_zero_of_eq_zero ν hx hz
  have han : AnalyticAt ℂ (zeroKernel ν) (x : ℂ) :=
    (analyticAt_regularized0F1 ((ν : ℂ) + 1) (-(((x : ℂ) / 2) ^ 2))).comp_of_eq
      (((analyticAt_id.div_const).fun_pow 2).fun_neg) rfl
  have hd := han.differentiableAt.hasDerivAt
  have him : (deriv (zeroKernel ν) (x : ℂ)).im = 0 :=
    hd.im_eq_zero_of_eventually_im_eq_zero (Eventually.of_forall fun t => by
      dsimp only
      rw [zeroKernel_ofReal]
      exact ofReal_im _)
  rw [hd.real_of_complex.deriv]
  intro hre
  exact hdne (Complex.ext hre him)

/-- The positive `J` zeros form a complete ordered family that is `C¹` in the order. -/
private theorem exists_besselJ_zero_family_contDiffOn :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi (-1)) := by
  let S (ν : ℝ) := {x : ℝ | 0 < x ∧ (zeroKernel ν x).re = 0}
  let j (ν : ℝ) (n : ℕ) := Set.nthLeast (S ν) n
  have hA (ν : ℝ) (hν : ν ∈ Ioi (-1 : ℝ)) :
      ∃ η > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝 ν, ∀ x ∈ Ioc (0 : ℝ) η, (zeroKernel t x).re ≠ 0 := by
    apply _root_.Real.exists_Ioc_eventually_ne_zero_of_ne
      (Y := fun ν x : ℝ => (zeroKernel ν x).re) contDiff_zeroKernel_re.continuous
    intro hzero
    have h0 : (zeroKernel ν ((0 : ℝ) : ℂ)).re = 0 := hzero
    apply zeroKernel_zero_ne_zero ν hν
    rw [← ofReal_zero, zeroKernel_ofReal, h0, ofReal_zero]
  have hrank (n : ℕ) (ν : ℝ) :
      ∃ x ∈ S ν, (S ν ∩ Iio x).encard = n := by
    have hdata := nthLeast_zeroKernel_spec ν
    have hset : S ν = range (j ν) := by
      ext x
      constructor
      · rintro ⟨hx, hzero⟩
        exact (hdata.2.2.2 x).mp ⟨hx, (zeroKernel_re_eq_zero_iff ν x hx).mp hzero⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(hdata.2.2.1 k).1, (zeroKernel_re_eq_zero_iff ν (j ν k) (hdata.2.2.1 k).1).mpr
          (hdata.2.2.1 k).2⟩
    rw [hset]
    exact ⟨j ν n, ⟨n, rfl⟩, hdata.1.encard_range_inter_Iio n⟩
  refine ⟨j, fun ν _ => nthLeast_zeroKernel_spec ν, fun n => ?_⟩
  exact _root_.Real.contDiffOn_nthLeast_zero (Y := fun ν x : ℝ => (zeroKernel ν x).re)
    (A := 0) isOpen_Ioi le_rfl contDiff_zeroKernel_re.contDiffOn deriv_zeroKernel_re_ne_zero
    (by simpa only [zero_add] using hA) (fun ν _ => hrank n ν)


/-- Each indexed zero is monotone in the order, from the Jacobi zero angles and their Bessel
limit. -/
private theorem monotoneOn_zero_family {j : ℝ → ℕ → ℝ}
    (hpoint : ∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
      (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
      ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) (k : ℕ) :
    MonotoneOn (fun ν => j ν k) (Ioi (-1)) := by
  classical
  have hindex (ν : ℝ) (hν : -1 < ν) :
      {t : ℝ | t ∈ Ioo 0 (j ν k) ∧ besselJ ν t = 0}.ncard = k := by
    have hdata := hpoint ν hν
    have hset : {t : ℝ | t ∈ Ioo 0 (j ν k) ∧ besselJ ν t = 0} =
        range (j ν) ∩ Iio (j ν k) := by
      ext t
      constructor
      · rintro ⟨ht, hzero⟩
        exact ⟨(hdata.2.2.2 t).mp ⟨ht.1, hzero⟩, ht.2⟩
      · rintro ⟨⟨m, rfl⟩, hlt⟩
        exact ⟨⟨(hdata.2.2.1 m).1, hlt⟩,(hdata.2.2.1 m).2⟩
    rw [hset, Set.ncard_def, hdata.1.encard_range_inter_Iio k]
    simp
  intro ν₁ hν₁ ν₂ hν₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  choose θ₁ hθ₁ hθ₁mem hθ₁root hθ₁rank using
    (fun m : ℕ => DLMF.OrthogonalPolynomials.exists_strictMono_jacobi_zero_angles
      hν₁ (by norm_num : (-1 : ℝ) < 0) m)
  choose θ₂ hθ₂ hθ₂mem hθ₂root hθ₂rank using
    (fun m : ℕ => DLMF.OrthogonalPolynomials.exists_strictMono_jacobi_zero_angles
      hν₂ (by norm_num : (-1 : ℝ) < 0) m)
  let t₁ (m : ℕ) : ℝ := if hm : k < m then θ₁ m ⟨k, hm⟩ else 0
  let t₂ (m : ℕ) : ℝ := if hm : k < m then θ₂ m ⟨k, hm⟩ else 0
  have ht₁ (m : ℕ) (hm : k < m) : t₁ m ∈ Ioo 0 Real.pi ∧
      DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₁ 0 m (Real.cos (t₁ m)) = 0 ∧
      {t : ℝ | t ∈ Ioo 0 (t₁ m) ∧
        DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₁ 0 m (Real.cos t) = 0}.ncard = k := by
    dsimp only [t₁]
    rw [dite_eq_left hm]
    exact ⟨hθ₁mem m ⟨k, hm⟩,(hθ₁root m _).mpr ⟨⟨k, hm⟩, rfl⟩,
      hθ₁rank m ⟨k, hm⟩⟩
  have ht₂ (m : ℕ) (hm : k < m) : t₂ m ∈ Ioo 0 Real.pi ∧
      DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₂ 0 m (Real.cos (t₂ m)) = 0 ∧
      {t : ℝ | t ∈ Ioo 0 (t₂ m) ∧
        DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₂ 0 m (Real.cos t) = 0}.ncard = k := by
    dsimp only [t₂]
    rw [dite_eq_left hm]
    exact ⟨hθ₂mem m ⟨k, hm⟩,(hθ₂root m _).mpr ⟨⟨k, hm⟩, rfl⟩,
      hθ₂rank m ⟨k, hm⟩⟩
  have hlim₁ := DLMF.OrthogonalPolynomials.tendsto_degree_mul_jacobi_zero_angle
    hν₁ (by norm_num : (-1 : ℝ) < 0) k ht₁
    ((hpoint ν₁ hν₁).2.2.1 k).1 ((hpoint ν₁ hν₁).2.2.1 k).2 (hindex ν₁ hν₁)
  have hlim₂ := DLMF.OrthogonalPolynomials.tendsto_degree_mul_jacobi_zero_angle
    hν₂ (by norm_num : (-1 : ℝ) < 0) k ht₂
    ((hpoint ν₂ hν₂).2.2.1 k).1 ((hpoint ν₂ hν₂).2.2.1 k).2 (hindex ν₂ hν₂)
  apply le_of_tendsto_of_tendsto hlim₁ hlim₂
  filter_upwards [eventually_gt_atTop k] with m hm
  dsimp only [t₁, t₂]
  rw [dite_eq_left hm, dite_eq_left hm]
  apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  exact (DLMF.OrthogonalPolynomials.lt_of_first_parameter_lt_of_jacobi_zero_angles
    hν₁ hlt (by norm_num : (-1 : ℝ) < 0) (hθ₁ m) (hθ₂ m) (hθ₁mem m) (hθ₂mem m)
    (fun i => (hθ₁root m _).mpr ⟨i, rfl⟩) (fun i => (hθ₂root m _).mpr ⟨i, rfl⟩)
    ⟨k, hm⟩).le

/-- Monotone indexed zeros are strictly monotone: a constant stretch would make the analytic
kernel vanish identically in the order. -/
private theorem strictMonoOn_zero_family {j : ℝ → ℕ → ℝ}
    (hpoint : ∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
      (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
      ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x)
    (hmono : ∀ k, MonotoneOn (fun ν => j ν k) (Ioi (-1))) (k : ℕ) :
    StrictMonoOn (fun ν => j ν k) (Ioi (-1)) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hle : j ν₁ k ≤ j ν₂ k := hmono k hν₁ hν₂ hlt.le
  by_contra! hbad
  have heq : j ν₁ k = j ν₂ k := le_antisymm hle hbad
  let x := j ν₁ k
  have hx : 0 < x := ((hpoint ν₁ hν₁).2.2.1 k).1
  let u : ℂ := -(((x : ℂ) / 2) ^ 2)
  let H (c : ℂ) := regularizedHGFun (∅ : Multiset ℂ) {c + 1} u
  have hinterval (ν : ℝ) (hν : ν ∈ Ioo ν₁ ν₂) : H ν = 0 := by
    have hνdom : -1 < ν := hν₁.trans hν.1
    have hlow := hmono k hν₁ hνdom hν.1.le
    have hhigh := hmono k hνdom hν₂ hν.2.le
    have hj : j ν k = x := by dsimp only [x];linarith [hlow, hhigh, heq]
    have hJ : besselJ ν x = 0 := by rw [← hj];exact ((hpoint ν hνdom).2.2.1 k).2
    rw [besselJ_eq_regularized,
      show -((x : ℂ) ^ 2 / 4) = -(((x : ℂ) / 2) ^ 2) by ring] at hJ
    have hP : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero))
    exact (mul_eq_zero.mp hJ).resolve_left hP
  have hH : AnalyticOnNhd ℂ H univ := by
    intro c _
    have hmap : AnalyticAt ℂ (fun w : ℂ => (w + 1, u)) c :=
      (analyticAt_id.fun_add analyticAt_const).prod analyticAt_const
    have h := (analyticOnNhd_regularized0F1 (c + 1, u) (mem_univ _)).comp_of_eq hmap rfl
    simpa only [H, Function.comp_def] using h
  let a : ℝ := (ν₁ + ν₂) / 2
  have ha : a ∈ Ioo ν₁ ν₂ := by dsimp only [a];constructor <;> linarith [hlt]
  have ht := Complex.tendsto_ofReal_nhdsNE a
  have hfreq : ∃ᶠ c in 𝓝[≠] (a : ℂ), H c = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    have hev : ∀ᶠ ν : ℝ in 𝓝[≠] a, ν ∈ Ioo ν₁ ν₂ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds ha.1 ha.2)
    exact hev.mono fun ν hν => hinterval ν hν
  have hall (c : ℂ) : H c = 0 :=
    hH.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
      (mem_univ (a : ℂ)) hfreq (mem_univ c)
  have hlim := tendsto_Gamma_mul_regularized0F1 u
  have hconst : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 1) := by
    apply hlim.congr
    intro ν
    have hz : regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} u = 0 := hall ν
    rw [hz, mul_zero]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- The positive `J` zeros form a complete ordered family that is `C1` and strictly
increasing in the order on `(-1,infinity)`. Olver, Chapter 7, Theorems 6.3–6.4,
p. 246, including the extension of monotonicity discussed there. -/
theorem exists_positive_besselJ_zero_family :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi (-1)) ∧
        StrictMonoOn (fun ν => j ν n) (Ioi (-1)) := by
  obtain ⟨j, hpoint, hc⟩ := exists_besselJ_zero_family_contDiffOn
  exact ⟨j, hpoint, fun k => ⟨hc k, strictMonoOn_zero_family hpoint
    (monotoneOn_zero_family hpoint) k⟩⟩

end DLMF.OrthogonalPolynomials
