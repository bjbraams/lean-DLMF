/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Basic.AnalyticFamilies
public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import DLMF.Bessel.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import Mathlib.Topology.Algebra.Polynomial
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Bessel.Basic.Equation

/-!
# Cylinder calculus and continuation on logarithmic branches

The lifted Bessel families are jointly entire in order and logarithmic argument, including
integer orders. The lifted `I/K` Wronskian is `-1` on every sheet. Their differential
equations, recurrences, integer half-turn monodromy and
modified/ordinary and Hankel–Macdonald connections hold on every sheet. The Chebyshev sine
polynomial clears
all removable integer-order quotients, including negative half-turns.

Joint analyticity uses TauCeti's Osgood theorem and Cauchy circle integrals through
`DLMFMathlib.Analysis.Complex.BivariateCalculus`. Exponential periodicity and Chebyshev
identities come from Mathlib. The formulas follow DLMF §§10.4, 10.6, 10.11 and 10.34.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.Bessel

/-- Negative integer orders of the lifted first-kind Bessel function have the usual parity. -/
theorem besselJOnLog_neg_int (n : ℤ) :
    (fun w : ℂ => besselJOnLog (-n) w) = fun w => (-1 : ℂ) ^ n * besselJOnLog n w := by
  have hleft : AnalyticOnNhd ℂ (fun w : ℂ => besselJOnLog (-n) w) univ :=
    fun w _ => (analyticOnNhd_besselJOnLog (-n, w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hright : AnalyticOnNhd ℂ (fun w : ℂ => (-1 : ℂ) ^ n * besselJOnLog n w) univ :=
    fun w _ => analyticAt_const.mul ((analyticOnNhd_besselJOnLog (n, w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id))
  apply hleft.eq_of_eventuallyEq hright (z₀ := 0)
  have hopen : IsOpen {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} := by
    constructor
    · exact neg_lt_zero.mpr Real.pi_pos
    · exact Real.pi_pos
  have hstrip : ∀ᶠ w : ℂ in 𝓝 0, -Real.pi < w.im ∧ w.im < Real.pi :=
    hopen.mem_nhds hmem
  have hexp : ∀ᶠ w : ℂ in 𝓝 0, exp w ∈ slitPlane :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [hstrip, hexp] with w hw he
  calc
    besselJOnLog (-n) w = besselJ (-n) (exp w) := by
      rw [← besselJOnLog_log _ he, log_exp hw.1 hw.2.le]
    _ = (-1 : ℂ) ^ n * besselJ n (exp w) := Complex.besselJ_neg_int n (exp w)
    _ = (-1 : ℂ) ^ n * besselJOnLog n w := by
      rw [← besselJOnLog_log _ he, log_exp hw.1 hw.2.le]

/-- The lifted modified first-kind Bessel function is unchanged by negating an integer order. -/
theorem besselIOnLog_neg_int (n : ℤ) :
    (fun w : ℂ => besselIOnLog (-n) w) = fun w => besselIOnLog n w := by
  have hleft : AnalyticOnNhd ℂ (fun w : ℂ => besselIOnLog (-n) w) univ :=
    fun w _ => (analyticOnNhd_besselIOnLog (-n, w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hright : AnalyticOnNhd ℂ (fun w : ℂ => besselIOnLog n w) univ :=
    fun w _ => (analyticOnNhd_besselIOnLog (n, w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  apply hleft.eq_of_eventuallyEq hright (z₀ := 0)
  have hopen : IsOpen {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} := by
    constructor
    · exact neg_lt_zero.mpr Real.pi_pos
    · exact Real.pi_pos
  have hstrip : ∀ᶠ w : ℂ in 𝓝 0, -Real.pi < w.im ∧ w.im < Real.pi :=
    hopen.mem_nhds hmem
  have hexp : ∀ᶠ w : ℂ in 𝓝 0, exp w ∈ slitPlane :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [hstrip, hexp] with w hw he
  calc
    besselIOnLog (-n) w = besselI (-n) (exp w) := by
      rw [← besselIOnLog_log _ he, log_exp hw.1 hw.2.le]
    _ = besselI n (exp w) := besselI_neg_int n (exp w)
    _ = besselIOnLog n w := by
      rw [← besselIOnLog_log _ he, log_exp hw.1 hw.2.le]


/-- Joint analyticity of the four lifted cylinder functions in order and logarithmic
argument, including the removable integer orders. Olver, Chapter 7, §§5–8,
pp. 238–253. -/
theorem analyticOnNhd_cylinderOnLog :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselJOnLog p.1 p.2) Set.univ ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselYOnLog p.1 p.2) Set.univ ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselIOnLog p.1 p.2) Set.univ ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselKOnLog p.1 p.2) Set.univ := by
  refine ⟨analyticOnNhd_besselJOnLog, ?_, analyticOnNhd_besselIOnLog, ?_⟩
  · have hnum : AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        besselJOnLog p.1 p.2 * cos (p.1 * π) - besselJOnLog (-p.1) p.2) univ := by
      intro p _
      have hneg : AnalyticAt ℂ (fun p : ℂ × ℂ => besselJOnLog (-p.1) p.2) p := by
        simpa only [Function.comp_def] using
          (analyticOnNhd_besselJOnLog (-p.1, p.2) (mem_univ _)).comp_of_eq
            (analyticAt_fst.fun_neg.prod analyticAt_snd) rfl
      have hmul : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 * π) p :=
        analyticAt_fst.fun_mul analyticAt_const
      have hcos : AnalyticAt ℂ (fun q : ℂ × ℂ => cos (q.1 * π)) p := by
        simpa only [Function.comp_def] using
          (Complex.analyticAt_cos (x := p.1 * π)).comp_of_eq hmul rfl
      exact ((analyticOnNhd_besselJOnLog p (mem_univ _)).fun_mul hcos).fun_sub hneg
    have hzero (n : ℤ) (w : ℂ) :
        besselJOnLog n w * cos ((n : ℂ) * π) - besselJOnLog (-n) w = 0 := by
      rw [congrFun (besselJOnLog_neg_int n) w, cos_int_mul_pi_complex]
      ring
    simpa only [besselYOnLog] using analyticOnNhd_div_sin_mul_pi_extension hnum hzero
  · have hnum : AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        π / 2 * (besselIOnLog (-p.1) p.2 - besselIOnLog p.1 p.2)) univ := by
      intro p _
      have hneg : AnalyticAt ℂ (fun p : ℂ × ℂ => besselIOnLog (-p.1) p.2) p := by
        simpa only [Function.comp_def] using
          (analyticOnNhd_besselIOnLog (-p.1, p.2) (mem_univ _)).comp_of_eq
            (analyticAt_fst.fun_neg.prod analyticAt_snd) rfl
      exact analyticAt_const.fun_mul (hneg.fun_sub (analyticOnNhd_besselIOnLog p (mem_univ _)))
    have hzero (n : ℤ) (w : ℂ) :
        (π : ℂ) / 2 * (besselIOnLog (-n) w - besselIOnLog n w) = 0 := by
      rw [congrFun (besselIOnLog_neg_int n) w, sub_self, mul_zero]
    simpa only [besselKOnLog] using analyticOnNhd_div_sin_mul_pi_extension hnum hzero


/-- The two order recurrences and the logarithmic derivative for all four ordinary
cylinder families, on every lift. Olver, Chapter 7, §§5–6. -/
theorem cylinderOnLog_recurrences (ν w : ℂ) :
    ∀ C ∈ ({besselJOnLog, besselYOnLog, hankelH1OnLog, hankelH2OnLog} :
      Set (ℂ → ℂ → ℂ)),
      C (ν - 1) w + C (ν + 1) w = 2 * ν * exp (-w) * C ν w ∧
      HasDerivAt (C ν) (exp w / 2 * (C (ν - 1) w - C (ν + 1) w)) w := by
  have hopen : IsOpen {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hstrip : ∀ᶠ v : ℂ in 𝓝 0, -Real.pi < v.im ∧ v.im < Real.pi :=
    hopen.mem_nhds hmem
  have hexp : ∀ᶠ v : ℂ in 𝓝 0, exp v ∈ slitPlane :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (by simp))
  have hevent : ∀ᶠ v : ℂ in 𝓝 0, exp v ∈ slitPlane ∧ log (exp v) = v := by
    filter_upwards [hstrip, hexp] with v hv he using ⟨he, log_exp hv.1 hv.2.le⟩
  have hgeneral (C f : ℂ → ℂ → ℂ)
      (hC : ∀ μ, AnalyticOnNhd ℂ (C μ) univ)
      (hlog : ∀ μ z, z ∈ slitPlane → C μ (log z) = f μ z)
      (hrec : ∀ μ z, z ∈ slitPlane →
        (2 * μ / z) * f μ z = f (μ - 1) z + f (μ + 1) z)
      (hder : ∀ μ z, z ∈ slitPlane →
        HasDerivAt (f μ) ((μ / z) * f μ z - f (μ + 1) z) z) :
      C (ν - 1) w + C (ν + 1) w = 2 * ν * exp (-w) * C ν w ∧
      HasDerivAt (C ν) (exp w / 2 * (C (ν - 1) w - C (ν + 1) w)) w := by
    have hnear (μ : ℂ) : C μ =ᶠ[𝓝 0] (fun v => f μ (exp v)) := by
      filter_upwards [hevent] with v hv
      rw [← hlog μ (exp v) hv.1, hv.2]
    have hrecLift : (fun v => C (ν - 1) v + C (ν + 1) v) =
        fun v => 2 * ν * exp (-v) * C ν v := by
      apply ((hC (ν - 1)).fun_add (hC (ν + 1))).eq_of_eventuallyEq
        (fun v _ => ((analyticAt_const.fun_mul analyticAt_const).fun_mul
          analyticAt_id.fun_neg.cexp).fun_mul (hC ν v (mem_univ _))) (z₀ := 0)
      filter_upwards [hevent, hnear (ν - 1), hnear (ν + 1), hnear ν] with v hv hm hp hc
      simp only [Function.comp_def, id_eq]
      rw [hm, hp, hc, exp_neg]
      exact (hrec ν (exp v) hv.1).symm.trans (by ring)
    have hG : AnalyticOnNhd ℂ (fun v => ν * C ν v - exp v * C (ν + 1) v) univ :=
      fun v _ => (analyticAt_const.fun_mul (hC ν v (mem_univ _))).fun_sub
        (analyticAt_id.cexp.fun_mul (hC (ν + 1) v (mem_univ _)))
    have hD : deriv (C ν) = fun v => ν * C ν v - exp v * C (ν + 1) v := by
      have hCD : AnalyticOnNhd ℂ (deriv (C ν)) univ :=
        fun v _ => (hC ν v (mem_univ _)).deriv
      apply hCD.eq_of_eventuallyEq hG (z₀ := 0)
      have hlocal : ∀ᶠ v in 𝓝 (0 : ℂ), C ν =ᶠ[𝓝 v] (fun u => f ν (exp u)) :=
        eventually_eventually_nhds.mpr (hnear ν)
      filter_upwards [hevent, hlocal, hnear ν, hnear (ν + 1)] with v hv hl hc hp
      have hd := ((hder ν (exp v) hv.1).comp v
        (Complex.hasDerivAt_exp v)).congr_of_eventuallyEq hl
      rw [hd.deriv, hc, hp]
      field_simp
    have hd := (hC ν w (mem_univ _)).differentiableAt.hasDerivAt
    rw [congrFun hD w] at hd
    refine ⟨congrFun hrecLift w, ?_⟩
    convert hd using 1
    have hr := congrFun hrecLift w
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination hr
  have hJ (μ : ℂ) : AnalyticOnNhd ℂ (besselJOnLog μ) univ := by
    intro v _
    exact (analyticOnNhd_cylinderOnLog.1 (μ, v) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hY (μ : ℂ) : AnalyticOnNhd ℂ (besselYOnLog μ) univ := by
    intro v _
    exact (analyticOnNhd_cylinderOnLog.2.1 (μ, v) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hJresult := hgeneral besselJOnLog besselJ hJ
    (fun μ z hz => besselJOnLog_log μ hz)
    (fun μ z hz => besselJ_add_sub (ν := μ) (slitPlane_ne_zero hz))
    (fun μ z hz => hasDerivAt_besselJ (ν := μ) hz)
  have hYresult := hgeneral besselYOnLog besselY hY
    (fun μ z hz => besselYOnLog_log μ hz)
    (fun μ z hz => besselY_add_sub μ hz)
    (fun μ z hz => hasDerivAt_besselY μ hz)
  intro C hC
  simp only [mem_insert_iff, mem_singleton_iff] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact hJresult
  · exact hYresult
  · exact hgeneral hankelH1OnLog hankelH1
      (fun μ v _ => (hJ μ v (mem_univ _)).fun_add
        (analyticAt_const.fun_mul (hY μ v (mem_univ _))))
      (fun μ z hz => by simp only [hankelH1OnLog, hankelH1,
        besselJOnLog_log μ hz, besselYOnLog_log μ hz])
      (fun μ z hz => by
        simp only [hankelH1]
        linear_combination besselJ_add_sub (ν := μ) (slitPlane_ne_zero hz) +
          I * besselY_add_sub μ hz)
      (fun μ z hz => hasDerivAt_hankelH1 μ hz)
  · exact hgeneral hankelH2OnLog hankelH2
      (fun μ v _ => (hJ μ v (mem_univ _)).fun_sub
        (analyticAt_const.fun_mul (hY μ v (mem_univ _))))
      (fun μ z hz => by simp only [hankelH2OnLog, hankelH2,
        besselJOnLog_log μ hz, besselYOnLog_log μ hz])
      (fun μ z hz => by
        simp only [hankelH2]
        linear_combination besselJ_add_sub (ν := μ) (slitPlane_ne_zero hz) -
          I * besselY_add_sub μ hz)
      (fun μ z hz => hasDerivAt_hankelH2 μ hz)

/-- Modified cylinder recurrences and logarithmic derivatives on every branch.
Olver, Chapter 7, §8, pp. 250–253. -/
theorem modifiedCylinderOnLog_recurrences (ν w : ℂ) :
    besselIOnLog (ν - 1) w - besselIOnLog (ν + 1) w =
      2 * ν * exp (-w) * besselIOnLog ν w ∧
    HasDerivAt (besselIOnLog ν)
      (exp w / 2 * (besselIOnLog (ν - 1) w + besselIOnLog (ν + 1) w)) w ∧
    besselKOnLog (ν + 1) w - besselKOnLog (ν - 1) w =
      2 * ν * exp (-w) * besselKOnLog ν w ∧
    HasDerivAt (besselKOnLog ν)
      (-(exp w / 2) * (besselKOnLog (ν - 1) w + besselKOnLog (ν + 1) w)) w := by
  have hopen : IsOpen {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hstrip : ∀ᶠ v : ℂ in 𝓝 0, -Real.pi < v.im ∧ v.im < Real.pi :=
    hopen.mem_nhds hmem
  have hexp : ∀ᶠ v : ℂ in 𝓝 0, exp v ∈ slitPlane :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (by simp))
  have hevent : ∀ᶠ v : ℂ in 𝓝 0, exp v ∈ slitPlane ∧ log (exp v) = v := by
    filter_upwards [hstrip, hexp] with v hv he using ⟨he, log_exp hv.1 hv.2.le⟩
  have hgeneral (C f : ℂ → ℂ → ℂ) (a b d : ℂ)
      (hC : ∀ μ, AnalyticOnNhd ℂ (C μ) univ)
      (hlog : ∀ μ z, z ∈ slitPlane → C μ (log z) = f μ z)
      (hrec : ∀ μ z, z ∈ slitPlane →
        (a * 2 * μ / z) * f μ z = f (μ - 1) z + b * f (μ + 1) z)
      (hder : ∀ μ z, z ∈ slitPlane →
        HasDerivAt (f μ) ((μ / z) * f μ z + d * f (μ + 1) z) z) :
      C (ν - 1) w + b * C (ν + 1) w = a * 2 * ν * exp (-w) * C ν w ∧
      HasDerivAt (C ν) (ν * C ν w + d * exp w * C (ν + 1) w) w := by
    have hnear (μ : ℂ) : C μ =ᶠ[𝓝 0] (fun v => f μ (exp v)) := by
      filter_upwards [hevent] with v hv
      rw [← hlog μ (exp v) hv.1, hv.2]
    have hL : AnalyticOnNhd ℂ (fun v => C (ν - 1) v + b * C (ν + 1) v) univ :=
      fun v _ => (hC (ν - 1) v (mem_univ _)).fun_add
        (analyticAt_const.fun_mul (hC (ν + 1) v (mem_univ _)))
    have hR : AnalyticOnNhd ℂ (fun v => a * 2 * ν * exp (-v) * C ν v) univ := by
      intro v _
      simpa only [Function.comp_def, id_eq] using
        (analyticAt_const.fun_mul analyticAt_id.fun_neg.cexp).fun_mul (hC ν v (mem_univ _))
    have hrecLift : (fun v => C (ν - 1) v + b * C (ν + 1) v) =
        fun v => a * 2 * ν * exp (-v) * C ν v := by
      apply hL.eq_of_eventuallyEq hR (z₀ := 0)
      filter_upwards [hevent, hnear (ν - 1), hnear (ν + 1), hnear ν] with v hv hm hp hc
      rw [hm, hp, hc, exp_neg]
      exact (hrec ν (exp v) hv.1).symm.trans (by ring)
    have hG : AnalyticOnNhd ℂ (fun v => ν * C ν v + d * exp v * C (ν + 1) v) univ :=
      fun v _ => (analyticAt_const.fun_mul (hC ν v (mem_univ _))).fun_add
        ((analyticAt_const.fun_mul analyticAt_id.cexp).fun_mul (hC (ν + 1) v (mem_univ _)))
    have hD : deriv (C ν) = fun v => ν * C ν v + d * exp v * C (ν + 1) v := by
      have hCD : AnalyticOnNhd ℂ (deriv (C ν)) univ :=
        fun v _ => (hC ν v (mem_univ _)).deriv
      apply hCD.eq_of_eventuallyEq hG (z₀ := 0)
      have hlocal : ∀ᶠ v in 𝓝 (0 : ℂ), C ν =ᶠ[𝓝 v] (fun u => f ν (exp u)) :=
        eventually_eventually_nhds.mpr (hnear ν)
      filter_upwards [hevent, hlocal, hnear ν, hnear (ν + 1)] with v hv hl hc hp
      have hd := ((hder ν (exp v) hv.1).comp v
        (Complex.hasDerivAt_exp v)).congr_of_eventuallyEq hl
      rw [hd.deriv, hc, hp]
      field_simp
    have hd := (hC ν w (mem_univ _)).differentiableAt.hasDerivAt
    rw [congrFun hD w] at hd
    exact ⟨congrFun hrecLift w, hd⟩
  have hI (μ : ℂ) : AnalyticOnNhd ℂ (besselIOnLog μ) univ := by
    intro v _
    exact (analyticOnNhd_cylinderOnLog.2.2.1 (μ, v) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hK (μ : ℂ) : AnalyticOnNhd ℂ (besselKOnLog μ) univ := by
    intro v _
    exact (analyticOnNhd_cylinderOnLog.2.2.2 (μ, v) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hIresult := hgeneral besselIOnLog besselI 1 (-1) 1 hI
    (fun μ z hz => besselIOnLog_log μ hz)
    (fun μ z hz => by
      simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
        (besselI_sub_add (ν := μ) (slitPlane_ne_zero hz)))
    (fun μ z hz => by simpa only [one_mul] using hasDerivAt_besselI (ν := μ) hz)
  have hKresult := hgeneral besselKOnLog besselK (-1) (-1) (-1) hK
    (fun μ z hz => besselKOnLog_log μ hz)
    (fun μ z hz => by
      have hr := besselK_add_sub μ hz
      linear_combination -hr)
    (fun μ z hz => by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using hasDerivAt_besselK μ hz)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hIresult hKresult
  refine ⟨hIresult.1, ?_, ?_, ?_⟩
  · convert hIresult.2 using 1
    have hr := hIresult.1
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination hr
  · linear_combination -hKresult.1
  · convert hKresult.2 using 1
    have hr := hKresult.1
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination -hr

/-- The lifted Bessel equations use `D_w² = z²D_z²+zD_z`.
Olver, Chapter 7, §§5–8. -/
theorem cylinderOnLog_ode (ν w : ℂ) :
    (∀ C ∈ ({besselJOnLog, besselYOnLog, hankelH1OnLog, hankelH2OnLog} :
      Set (ℂ → ℂ → ℂ)),
      iteratedDeriv 2 (C ν) w + ((exp w) ^ 2 - ν ^ 2) * C ν w = 0) ∧
    iteratedDeriv 2 (besselIOnLog ν) w - ((exp w) ^ 2 + ν ^ 2) * besselIOnLog ν w = 0 ∧
    iteratedDeriv 2 (besselKOnLog ν) w - ((exp w) ^ 2 + ν ^ 2) * besselKOnLog ν w = 0 := by
  have hgeneral (C : ℂ → ℂ → ℂ) (s t : ℂ) (hs : s ^ 2 = 1)
      (hd : ∀ μ u, HasDerivAt (C μ) (μ * C μ u + s * exp u * C (μ + 1) u) u)
      (hr : ∀ μ u, C (μ + 2) u = t * C μ u - 2 * s * (μ + 1) * exp (-u) * C (μ + 1) u) :
      iteratedDeriv 2 (C ν) w - (t * exp w ^ 2 + ν ^ 2) * C ν w = 0 := by
    have hD (μ : ℂ) : deriv (C μ) = fun u => μ * C μ u + s * exp u * C (μ + 1) u :=
      funext (fun u => (hd μ u).deriv)
    have hdd := ((hd ν w).const_mul ν).add
      (((Complex.hasDerivAt_exp w).const_mul s).mul (hd (ν + 1) w))
    have hfunc : ((fun y => ν * C ν y) + (fun y => s * exp y) * C (ν + 1)) =
        (fun u => ν * C ν u + s * exp u * C (ν + 1) u) := rfl
    rw [hfunc, ← hD ν] at hdd
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdd.deriv]
    rw [show ν + 1 + 1 = ν + 2 by ring, hr ν w, exp_neg]
    have hs3 : s ^ 3 = s := by linear_combination s * hs
    field_simp
    ring_nf
    simp only [hs, hs3]
    ring
  have hordinary C (hC : C ∈ ({besselJOnLog, besselYOnLog, hankelH1OnLog, hankelH2OnLog} :
      Set (ℂ → ℂ → ℂ))) (μ u : ℂ) :
      HasDerivAt (C μ) (μ * C μ u + (-1) * exp u * C (μ + 1) u) u := by
    have hd := (cylinderOnLog_recurrences μ u C hC).2
    convert hd using 1
    have hr := (cylinderOnLog_recurrences μ u C hC).1
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination -hr
  have hI (μ u : ℂ) : HasDerivAt (besselIOnLog μ)
      (μ * besselIOnLog μ u + 1 * exp u * besselIOnLog (μ + 1) u) u := by
    have hd := (modifiedCylinderOnLog_recurrences μ u).2.1
    convert hd using 1
    have hr := (modifiedCylinderOnLog_recurrences μ u).1
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination -hr
  have hK (μ u : ℂ) : HasDerivAt (besselKOnLog μ)
      (μ * besselKOnLog μ u + (-1) * exp u * besselKOnLog (μ + 1) u) u := by
    have hd := (modifiedCylinderOnLog_recurrences μ u).2.2.2
    convert hd using 1
    have hr := (modifiedCylinderOnLog_recurrences μ u).2.2.1
    rw [exp_neg] at hr
    field_simp at hr ⊢
    linear_combination -hr
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    have h := hgeneral C (-1) (-1) (by norm_num) (hordinary C hC) (fun μ u => by
      have hr := (cylinderOnLog_recurrences (μ + 1) u C hC).1
      simp only [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hr
      linear_combination hr)
    linear_combination h
  · have h := hgeneral besselIOnLog 1 1 (by norm_num) hI (fun μ u => by
      have hr := (modifiedCylinderOnLog_recurrences (μ + 1) u).1
      simp only [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hr
      linear_combination -hr)
    simpa only [one_mul] using h
  · have h := hgeneral besselKOnLog (-1) 1 (by norm_num) hK (fun μ u => by
      have hr := (modifiedCylinderOnLog_recurrences (μ + 1) u).2.2.1
      simp only [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hr
      linear_combination hr)
    simpa only [one_mul] using h

/-- The exact I/J rotation with a correlated logarithmic half-turn.
Olver, Chapter 7, §8. -/
theorem besselIOnLog_eq_besselJOnLog (ν w : ℂ) :
    besselIOnLog ν w = exp (-I * π * ν / 2) * besselJOnLog ν (w + I * π / 2) := by
  have he : exp (w + I * π / 2) = exp w * I := by
    rw [exp_add, show I * π / 2 = (π : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
  have harg : -((exp (w + I * π / 2) / 2) ^ 2) = exp w ^ 2 / 4 := by
    rw [he, div_pow, mul_pow, I_sq]
    ring_nf
  simp only [besselJOnLog, besselIOnLog, harg]
  rw [← mul_assoc, ← exp_add]
  congr 1
  ring_nf

/-- First-kind cylinder monodromy for every integer half-turn and complex order.
Olver, Chapter 7, §§5–8 and Chapter 10, §3. -/
theorem besselFirstKindOnLog_add_int_mul_pi (ν w : ℂ) (m : ℤ) :
    besselJOnLog ν (w + m * π * I) = exp (m * π * I * ν) * besselJOnLog ν w ∧
    besselIOnLog ν (w + m * π * I) = exp (m * π * I * ν) * besselIOnLog ν w := by
  have he : exp (w + m * π * I) ^ 2 = exp w ^ 2 := by
    rw [← exp_nat_mul, ← exp_nat_mul, mul_add, exp_add]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * (m * π * I) = (m : ℂ) * (2 * π * I) by ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hp : exp (ν * (w + m * π * I - Real.log 2)) =
      exp (m * π * I * ν) * exp (ν * (w - Real.log 2)) := by
    rw [show ν * (w + m * π * I - Real.log 2) =
      m * π * I * ν + ν * (w - Real.log 2) by ring, exp_add]
  constructor
  · simp only [besselJOnLog, hp, div_pow, he]
    ring_nf
  · simp only [besselIOnLog, hp, he]
    ring_nf

/-- Second-kind cylinder monodromy, cleared at every integer order by the Chebyshev
sine polynomial. Olver, Chapter 7, §§5–6 and Chapter 10, §3. -/
theorem besselYOnLog_add_int_mul_pi (ν w : ℂ) (m : ℤ) :
    besselYOnLog ν (w + m * π * I) =
      exp (-m * π * I * ν) * besselYOnLog ν w +
        2 * I * cos (π * ν) * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * ν)) *
          besselJOnLog ν w := by
  have hY (v : ℂ) : Continuous (fun μ : ℂ => besselYOnLog μ v) := by
    have hm : Continuous (fun μ : ℂ => (μ, v)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using analyticOnNhd_cylinderOnLog.2.1.continuous.comp hm
  have hJ : Continuous (fun μ : ℂ => besselJOnLog μ w) := by
    have hm : Continuous (fun μ : ℂ => (μ, w)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using analyticOnNhd_cylinderOnLog.1.continuous.comp hm
  have hright : Continuous (fun μ : ℂ =>
      exp (-m * π * I * μ) * besselYOnLog μ w +
        2 * I * cos (π * μ) * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) *
          besselJOnLog μ w) := by
    fun_prop
  apply Complex.eq_of_continuous_of_eq_off_int (hY _) hright
  intro μ hμ
  have hni : ¬ ∃ k : ℤ, μ = k := by simpa only [not_exists] using hμ
  have hs := sin_mul_pi_ne_zero hμ
  have hcheb := Polynomial.Chebyshev.U_complex_cos (θ := π * μ) (m - 1)
  have hsin : exp (m * π * I * μ) - exp (-m * π * I * μ) =
      2 * I * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) * sin (μ * π) := by
    have htwo := Complex.two_sin ((m : ℂ) * (π * μ))
    have hc : sin ((m : ℂ) * (π * μ)) =
        (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) * sin (μ * π) := by
      simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel, mul_comm μ π] using hcheb.symm
    rw [hc] at htwo
    have hsq := Complex.I_sq
    convert congrArg (fun z : ℂ => I * z) htwo.symm using 1 <;> ring_nf
    simp only [hsq]
    ring
  simp only [besselYOnLog, hni, ↓reduceIte,
    (besselFirstKindOnLog_add_int_mul_pi μ w m).1,
    (besselFirstKindOnLog_add_int_mul_pi (-μ) w m).1]
  rw [show m * (π : ℂ) * I * -μ = -m * π * I * μ by ring]
  simp only [mul_comm (π : ℂ) μ] at hsin ⊢
  have hs' : sin ((π : ℂ) * μ) ≠ 0 := by simpa only [mul_comm (π : ℂ) μ] using hs
  field_simp [hs, hs']
  ring_nf at hsin ⊢
  linear_combination (besselJOnLog μ w * cos ((π : ℂ) * μ)) * hsin

/-- Modified second-kind monodromy with the removable sine quotient cleared.
This includes all integer orders and positive or negative integer half-turns.
Olver, Chapter 7, §8 and Chapter 10, §3. -/
theorem besselKOnLog_add_int_mul_pi (ν w : ℂ) (m : ℤ) :
    besselKOnLog ν (w + m * π * I) =
      exp (-m * π * I * ν) * besselKOnLog ν w -
        π * I * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * ν)) * besselIOnLog ν w := by
  have hY (v : ℂ) : Continuous (fun μ : ℂ => besselKOnLog μ v) := by
    have hm : Continuous (fun μ : ℂ => (μ, v)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using analyticOnNhd_cylinderOnLog.2.2.2.continuous.comp hm
  have hJ : Continuous (fun μ : ℂ => besselIOnLog μ w) := by
    have hm : Continuous (fun μ : ℂ => (μ, w)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using analyticOnNhd_cylinderOnLog.2.2.1.continuous.comp hm
  have hright : Continuous (fun μ : ℂ =>
      exp (-m * π * I * μ) * besselKOnLog μ w -
        π * I * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) *
          besselIOnLog μ w) := by
    fun_prop
  apply Complex.eq_of_continuous_of_eq_off_int (hY _) hright
  intro μ hμ
  have hni : ¬ ∃ k : ℤ, μ = k := by simpa only [not_exists] using hμ
  have hs := sin_mul_pi_ne_zero hμ
  have hcheb := Polynomial.Chebyshev.U_complex_cos (θ := π * μ) (m - 1)
  have hsin : exp (m * π * I * μ) - exp (-m * π * I * μ) =
      2 * I * (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) * sin (μ * π) := by
    have htwo := Complex.two_sin ((m : ℂ) * (π * μ))
    have hc : sin ((m : ℂ) * (π * μ)) =
        (Polynomial.Chebyshev.U ℂ (m - 1)).eval (cos (π * μ)) * sin (μ * π) := by
      simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel, mul_comm μ π] using hcheb.symm
    rw [hc] at htwo
    have hsq := Complex.I_sq
    convert congrArg (fun z : ℂ => I * z) htwo.symm using 1 <;> ring_nf
    simp only [hsq]
    ring
  simp only [besselKOnLog, hni, ↓reduceIte,
    (besselFirstKindOnLog_add_int_mul_pi μ w m).2,
    (besselFirstKindOnLog_add_int_mul_pi (-μ) w m).2]
  rw [show m * (π : ℂ) * I * -μ = -m * π * I * μ by ring]
  simp only [mul_comm (π : ℂ) μ] at hsin ⊢
  have hs' : sin ((π : ℂ) * μ) ≠ 0 := by simpa only [mul_comm (π : ℂ) μ] using hs
  field_simp [hs, hs']
  ring_nf at hsin ⊢
  linear_combination -besselIOnLog μ w * hsin

/-- The exact connection producing both I exponentials in the upper or lower continued
sector. Olver, Chapter 7, §8. -/
theorem besselIOnLog_eq_besselKOnLog_connection (ν w : ℂ) (upper : Bool) :
    besselIOnLog ν w =
      if upper then
        (besselKOnLog ν (w - π * I) - exp (π * I * ν) * besselKOnLog ν w) / (π * I)
      else
        (exp (-π * I * ν) * besselKOnLog ν w - besselKOnLog ν (w + π * I)) / (π * I) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  cases upper
  · have h := besselKOnLog_add_int_mul_pi ν w 1
    norm_num only [Int.cast_one, one_mul, neg_mul, sub_self,
      Polynomial.Chebyshev.U_zero, Polynomial.eval_one] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h]
    field_simp [hπ, I_ne_zero]
    ring
  · have h := besselKOnLog_add_int_mul_pi ν w (-1)
    norm_num only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg,
      show (-1 : ℤ) - 1 = -2 by norm_num, Polynomial.Chebyshev.U_neg_two,
      Polynomial.eval_neg, Polynomial.eval_one, mul_neg, mul_one, sub_neg_eq_add] at h
    simp only [↓reduceIte]
    rw [show w - π * I = w + -((π : ℂ) * I) by ring, h]
    field_simp [hπ, I_ne_zero]
    ring

/-- The first Hankel function is the quarter-turn Macdonald solution on every logarithmic
sheet, including all integer orders. -/
theorem hankelH1OnLog_eq_besselKOnLog (ν w : ℂ) :
    hankelH1OnLog ν w = 2 / ((π : ℂ) * I) * exp (-I * π * ν / 2) *
      besselKOnLog ν (w - I * π / 2) := by
  have hJ : Continuous (fun μ : ℂ => besselJOnLog μ w) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.1.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hY : Continuous (fun μ : ℂ => besselYOnLog μ w) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.2.1.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hK : Continuous (fun μ : ℂ => besselKOnLog μ (w - I * π / 2)) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.2.2.2.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hleft : Continuous (fun μ : ℂ => hankelH1OnLog μ w) := by
    dsimp only [hankelH1OnLog]
    fun_prop
  have hright : Continuous (fun μ : ℂ => 2 / ((π : ℂ) * I) * exp (-I * π * μ / 2) *
      besselKOnLog μ (w - I * π / 2)) := by fun_prop
  apply Complex.eq_of_continuous_of_eq_off_int hleft hright
  intro μ hμ
  have hni : ¬ ∃ n : ℤ, μ = n := by simpa only [not_exists] using hμ
  have hI (v : ℂ) : besselIOnLog v (w - I * π / 2) =
      exp (-I * π * v / 2) * besselJOnLog v w := by
    have h := besselIOnLog_eq_besselJOnLog v (w - I * π / 2)
    rwa [show w - I * π / 2 + I * π / 2 = w by ring] at h
  simp only [hankelH1OnLog, besselYOnLog, besselKOnLog, hni, ↓reduceIte]
  rw [hI, hI]
  have hs := sin_mul_pi_ne_zero hμ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hep : exp (-I * π * μ / 2) * exp (-I * π * -μ / 2) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  have hem : exp (-I * π * μ / 2) ^ 2 = cos (μ * π) - I * sin (μ * π) := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℂ) * (-I * π * μ / 2) = -(μ * π) * I by
      push_cast; ring, exp_mul_I, cos_neg, sin_neg]
    ring
  set ep := exp (-I * π * -μ / 2)
  set em := exp (-I * π * μ / 2)
  set S := sin (μ * π)
  set C := cos (μ * π)
  field_simp [hs, hpi]
  ring_nf
  rw [I_sq]
  linear_combination besselJOnLog μ w * hem - besselJOnLog (-μ) w * hep

/-- The second Hankel function is the opposite quarter-turn Macdonald solution on every
logarithmic sheet, including all integer orders. -/
theorem hankelH2OnLog_eq_besselKOnLog (ν w : ℂ) :
    hankelH2OnLog ν w = -2 / ((π : ℂ) * I) * exp (I * π * ν / 2) *
      besselKOnLog ν (w + I * π / 2) := by
  have hJ : Continuous (fun μ : ℂ => besselJOnLog μ w) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.1.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hY : Continuous (fun μ : ℂ => besselYOnLog μ w) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.2.1.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hK : Continuous (fun μ : ℂ => besselKOnLog μ (w + I * π / 2)) := by
    simpa only [Function.comp_def, id_eq] using analyticOnNhd_cylinderOnLog.2.2.2.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hleft : Continuous (fun μ : ℂ => hankelH2OnLog μ w) := by
    dsimp only [hankelH2OnLog]
    fun_prop
  have hright : Continuous (fun μ : ℂ => -2 / ((π : ℂ) * I) * exp (I * π * μ / 2) *
      besselKOnLog μ (w + I * π / 2)) := by fun_prop
  apply Complex.eq_of_continuous_of_eq_off_int hleft hright
  intro μ hμ
  have hni : ¬ ∃ n : ℤ, μ = n := by simpa only [not_exists] using hμ
  have hI (v : ℂ) : besselIOnLog v (w + I * π / 2) =
      exp (I * π * v / 2) * besselJOnLog v w := by
    have h := besselIOnLog_eq_besselJOnLog v (w + I * π / 2)
    have hJshift := (besselFirstKindOnLog_add_int_mul_pi v w 1).1
    norm_num only [Int.cast_one, one_mul] at hJshift
    rw [show w + I * π / 2 + I * π / 2 = w + π * I by ring, hJshift] at h
    have hE : exp (-I * π * v / 2) * exp (π * I * v) = exp (I * π * v / 2) := by
      rw [← exp_add]
      congr 1
      ring
    rwa [← mul_assoc, hE] at h
  simp only [hankelH2OnLog, besselYOnLog, besselKOnLog, hni, ↓reduceIte]
  rw [hI, hI]
  have hs := sin_mul_pi_ne_zero hμ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hep : exp (I * π * μ / 2) * exp (I * π * -μ / 2) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  have hem : exp (I * π * μ / 2) ^ 2 = cos (μ * π) + I * sin (μ * π) := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℂ) * (I * π * μ / 2) = (μ * π) * I by
      push_cast; ring, exp_mul_I]
    ring
  set ep := exp (I * π * -μ / 2)
  set em := exp (I * π * μ / 2)
  set S := sin (μ * π)
  set C := cos (μ * π)
  field_simp [hs, hpi]
  ring_nf
  rw [I_sq]
  linear_combination -besselJOnLog μ w * hem + besselJOnLog (-μ) w * hep

/-- The `I/K` Wronskian with logarithmic differentiation is `-1` on every sheet,
for every complex order, including integer orders (DLMF 10.28.2). -/
@[dlmf 10.28.E2]
theorem wronskian_besselIOnLog_besselKOnLog (ν w : ℂ) :
    ODE.wronskian (besselIOnLog ν) (besselKOnLog ν) w = -1 := by
  have hI (μ : ℂ) : AnalyticOnNhd ℂ (besselIOnLog μ) univ :=
    fun z _ => (analyticOnNhd_cylinderOnLog.2.2.1 (μ, z) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hK (μ : ℂ) : AnalyticOnNhd ℂ (besselKOnLog μ) univ :=
    fun z _ => (analyticOnNhd_cylinderOnLog.2.2.2 (μ, z) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have hW : AnalyticOnNhd ℂ (ODE.wronskian (besselIOnLog ν) (besselKOnLog ν)) univ :=
    ((hI ν).mul (hK ν).deriv).sub ((hK ν).mul (hI ν).deriv)
  have hopen : IsOpen {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ {v : ℂ | -Real.pi < v.im ∧ v.im < Real.pi} :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hstrip : ∀ᶠ v : ℂ in 𝓝 0, -Real.pi < v.im ∧ v.im < Real.pi :=
    hopen.mem_nhds hmem
  have hexp : ∀ᶠ v : ℂ in 𝓝 0, exp v ∈ slitPlane :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (by simp))
  have hInear : besselIOnLog ν =ᶠ[𝓝 0] fun v => besselI ν (exp v) := by
    filter_upwards [hstrip, hexp] with v hv he
    rw [← besselIOnLog_log ν he, log_exp hv.1 hv.2.le]
  have hKnear : besselKOnLog ν =ᶠ[𝓝 0] fun v => besselK ν (exp v) := by
    filter_upwards [hstrip, hexp] with v hv he
    rw [← besselKOnLog_log ν he, log_exp hv.1 hv.2.le]
  have hIloc : ∀ᶠ v in 𝓝 (0 : ℂ), besselIOnLog ν =ᶠ[𝓝 v] fun u => besselI ν (exp u) :=
    eventually_eventually_nhds.mpr hInear
  have hKloc : ∀ᶠ v in 𝓝 (0 : ℂ), besselKOnLog ν =ᶠ[𝓝 v] fun u => besselK ν (exp u) :=
    eventually_eventually_nhds.mpr hKnear
  have heq :
    ODE.wronskian (besselIOnLog ν) (besselKOnLog ν) = fun _ => (-1 : ℂ) := by
    apply hW.eq_of_eventuallyEq (analyticOnNhd_const (v := (-1 : ℂ))) (z₀ := 0)
    filter_upwards [hIloc, hKloc, hInear, hKnear, hexp] with v hi hk hvI hvK he
    have hdI := (((hasDerivAt_besselI (ν := ν) he).comp v
      (Complex.hasDerivAt_exp v)).congr_of_eventuallyEq hi).deriv
    have hdK := (((hasDerivAt_besselK ν he).comp v
      (Complex.hasDerivAt_exp v)).congr_of_eventuallyEq hk).deriv
    dsimp only [ODE.wronskian]
    rw [hdI, hdK, hvI, hvK]
    have h := wronskian_besselK_besselI ν he
    rw [(hasDerivAt_besselK ν he).deriv, (hasDerivAt_besselI (ν := ν) he).deriv] at h
    have hn := exp_ne_zero v
    field_simp [hn] at h ⊢
    linear_combination -h
  exact congrFun heq w

end DLMF.Bessel
