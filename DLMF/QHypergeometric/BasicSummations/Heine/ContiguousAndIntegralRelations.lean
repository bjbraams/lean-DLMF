/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.BasicSummations.Heine.Transformations
public import DLMF.QHypergeometric.BasicSummations.OnePhiZero
public import DLMFMathlib.Analysis.Complex.SeparatingContour
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import DLMF.QHypergeometric.Convergence
import DLMF.QSeries.RamanujanPsi
import DLMF.QSeries.Pochhammer
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Contiguous, differential and integral relations for two-phi-one

The contiguous relations, q-derivatives, q-differential equation and integral
representations of `₂φ₁` follow DLMF 17.6.17–17.6.29, on their stated domains
of convergence.

## Main results

* `heine_contiguous_c_div_q_sub`.
* `heine_contiguous_three_term_c`.
* `heine_qDifferentialEquation`.
* `heine_jackson_integral`.
* `heine_mellin_barnes`.
-/

public noncomputable section

open Complex Filter Finset Set MeasureTheory DLMF.QSeries
open scoped Real Topology

namespace DLMF.QHypergeometric

/-- Heine's contiguous relation in the lower parameter `c/q` versus `c` (DLMF 17.6.E17). -/
@[dlmf 17.6.E17]
theorem heine_contiguous_c_div_q_sub {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c/q] q) :
    qPhi [a, b] [c/q] q z-qPhi [a, b] [c] q z=c*z*(1-a)*(1-b)/((q-c)*(1-c))*qPhi [a*q, b*q]
        [c*q] q z := by
  have hc := qDenominatorRegular_of_div_q hq0 hd
  have hc' := qDenominatorRegular_mul_q hc
  have h1 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have h2 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hc
  have h3 := hasSum_prependZero ((hasSum_qPhi_two_one (a := a*q) (b := b*q) hq0 hq hz hc').mul_left
    (c*z*(1-a)*(1-b)/((q-c)*(1-c))))
  refine (h1.sub h2).unique (h3.congr_fun ?_)
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hc
  have hcq1 := one_sub_ne_zero_of_qDenominatorRegular hd
  have hqc : q-c≠0 := by
    intro h; apply hcq1; rw [show c=q by linear_combination -h]; field_simp; ring
  intro n
  cases n with
  | zero => simp [prependZero]
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hc n
    have hcn : 1-c*q^n≠0 := fun h => hc c (by simp) n (by linear_combination -h)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_succ' a,qPochhammer_succ' b,qPochhammer_succ' (c/q),div_mul_cancel₀ _ hq0,
      qPochhammer_succ c,qPochhammer_mul_q hc1,qPochhammer_succ q,pow_succ z]
    field_simp
    ring

/-- Heine's contiguous relation in the upper parameter `aq` versus `a` (DLMF 17.6.E18). -/
@[dlmf 17.6.E18]
theorem heine_contiguous_a_mul_q_sub {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    qPhi [a*q,b] [c] q z-qPhi [a,b] [c] q z=a*z*(1-b)/(1-c)*qPhi [a*q,b*q] [c*q] q z := by
  have h1 := hasSum_qPhi_two_one (a := a*q) (b := b) hq0 hq hz hd
  have h2 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have hd' := qDenominatorRegular_mul_q hd
  have h3 := hasSum_prependZero ((hasSum_qPhi_two_one (a := a*q) (b := b*q) hq0 hq hz hd').mul_left
    (a*z*(1-b)/(1-c)))
  refine (h1.sub h2).unique (h3.congr_fun ?_)
  intro n
  cases n with
  | zero => simp [prependZero]
  | succ n =>
    simp only [prependZero]
    have hc1 := one_sub_ne_zero_of_qDenominatorRegular hd
    have hcq := qPochhammer_ne_zero_of_qDenominatorRegular hq hd' n
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_succ (a*q),qPochhammer_succ' a,qPochhammer_succ' b,qPochhammer_succ' c,
      qPochhammer_succ q,pow_succ z]
    field_simp
    ring

/-- Heine's contiguous relation shifting `a` and `c` together (DLMF 17.6.E19). -/
@[dlmf 17.6.E19]
theorem heine_contiguous_a_mul_q_c_mul_q_sub {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    qPhi [a*q, b] [c*q] q z-qPhi [a, b] [c] q z=z*(1-b)*(a-c)/((1-c)*(1-c*q))*qPhi [a*q, b*q]
        [c*q^2] q z := by
  have hc' := qDenominatorRegular_mul_q hd
  have hc'' : QDenominatorRegular [c*q^2] q := by
    simpa [pow_two,mul_assoc] using qDenominatorRegular_mul_q hc'
  have h1 := hasSum_qPhi_two_one (a := a*q) (b := b) hq0 hq hz hc'
  have h2 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have h3 := hasSum_prependZero ((hasSum_qPhi_two_one (a := a*q) (b := b*q) hq0 hq hz hc'').mul_left
    (z*(1-b)*(a-c)/((1-c)*(1-c*q))))
  refine (h1.sub h2).unique (h3.congr_fun ?_)
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hd
  have hcq1 := one_sub_ne_zero_of_qDenominatorRegular hc'
  intro n
  cases n with
  | zero => simp [prependZero]
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hc' n
    have hcn : 1-c*q*q^n≠0 := fun h => hc' (c*q) (by simp) n (by linear_combination -h)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [show c*q^2=(c*q)*q by ring,qPochhammer_mul_q hcq1,
      qPochhammer_succ (a*q),qPochhammer_succ' a,qPochhammer_succ' b,qPochhammer_succ (c*q),
      qPochhammer_succ' c,qPochhammer_succ q,pow_succ z]
    generalize qPochhammer (a*q) q n = A
    generalize qPochhammer (b*q) q n = B
    generalize qPochhammer (c*q) q n = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    generalize q^n = Q at hcn hqn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-c*q*Q = D1 at hcn ⊢
    generalize hD2 : 1-c*q = D2 at hcq1 ⊢
    generalize hD3 : 1-c = D3 at hc1 ⊢
    field_simp
    simp only [← hD0,← hD1,← hD3]
    ring

/-- Heine's contiguous relation for `(aq, b/q)` versus `(a, b)` (DLMF 17.6.E20). -/
@[dlmf 17.6.E20]
theorem heine_contiguous_a_mul_q_b_div_q_sub {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    qPhi [a*q,b/q] [c] q z-qPhi [a,b] [c] q z=z*(a-b/q)/(1-c)*qPhi [a*q,b] [c*q] q z := by
  have hc' := qDenominatorRegular_mul_q hd
  have h1 := hasSum_qPhi_two_one (a := a*q) (b := b/q) hq0 hq hz hd
  have h2 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have h3 := hasSum_prependZero ((hasSum_qPhi_two_one (a := a*q) (b := b) hq0 hq hz hc').mul_left
    (z*(a-b/q)/(1-c)))
  refine (h1.sub h2).unique (h3.congr_fun ?_)
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hd
  intro n
  cases n with
  | zero => simp [prependZero]
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hc' n
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_succ (a*q),qPochhammer_succ' a,qPochhammer_succ' (b/q),div_mul_cancel₀ _ hq0,
      qPochhammer_succ b,qPochhammer_succ' c,qPochhammer_succ q,pow_succ z]
    field_simp
    ring

/-- Heine's contiguous relation `b(1-a)φ(aq,b) - a(1-b)φ(a,bq) = (b-a)φ(a,b)` (DLMF 17.6.E21). -/
@[dlmf 17.6.E21]
theorem heine_contiguous_a_mul_q_b_mul_q {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    b*(1-a)*qPhi [a*q,b] [c] q z-a*(1-b)*qPhi [a,b*q] [c] q z=(b-a)*qPhi [a,b] [c] q z := by
  have h1 := (hasSum_qPhi_two_one (a := a*q) (b := b) hq0 hq hz hd).mul_left (b*(1-a))
  have h2 := (hasSum_qPhi_two_one (a := a) (b := b*q) hq0 hq hz hd).mul_left (a*(1-b))
  have h3 := (hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd).mul_left (b-a)
  refine (h1.sub h2).unique (h3.congr_fun ?_)
  intro n
  have ha1 : (1-a)*qPochhammer (a*q) q n=qPochhammer a q n*(1-a*q^n) := by
    rw [← qPochhammer_succ',qPochhammer_succ]
  have hb1 : (1-b)*qPochhammer (b*q) q n=qPochhammer b q n*(1-b*q^n) := by
    rw [← qPochhammer_succ',qPochhammer_succ]
  have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hd n
  have hqq := qPochhammer_self_ne_zero hq n
  field_simp
  linear_combination (b*qPochhammer b q n*z^n)*ha1-(a*qPochhammer a q n*z^n)*hb1

/-- Heine's contiguous relation between `φ(a,b/q)`, `φ(a/q,b)` and `φ(a,b)` (DLMF 17.6.E22). -/
@[dlmf 17.6.E22]
theorem heine_contiguous_a_div_q_b_div_q {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    a*(c-b)*qPhi [a, b/q] [c] q z-b*(c-a)*qPhi [a/q, b] [c] q z=(a-b)*(c-a*b*z/q)*qPhi
        [a, b] [c] q z := by
  have h0 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have h1 := (hasSum_qPhi_two_one (a := a) (b := b/q) hq0 hq hz hd).mul_left (a*(c-b))
  have h2 := (hasSum_qPhi_two_one (a := a/q) (b := b) hq0 hq hz hd).mul_left (b*(c-a))
  have h3 := (h0.mul_left ((a-b)*c)).sub (hasSum_prependZero (h0.mul_left ((a-b)*(a*b/q)*z)))
  have key := (h1.sub h2).unique (h3.congr_fun ?_)
  · rw [key]; ring
  intro n
  cases n with
  | zero => simp [prependZero]; ring
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hd n
    have hcn : 1-c*q^n≠0 := fun h => hd c (by simp) n (by linear_combination -h)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_succ' (b/q),qPochhammer_succ' (a/q),div_mul_cancel₀ _ hq0,div_mul_cancel₀ _ hq0,
      qPochhammer_succ a,qPochhammer_succ b,qPochhammer_succ c,qPochhammer_succ q,pow_succ z]
    generalize qPochhammer a q n = A
    generalize qPochhammer b q n = B
    generalize qPochhammer c q n = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    generalize q^n = Q at hcn hqn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-c*Q = D1 at hcn ⊢
    field_simp
    simp only [← hD0,← hD1]
    ring

/-- Heine's three-term contiguous relation between `φ(a/q,b)`, `φ(aq,b)` and `φ(a,b)` (DLMF
17.6.E23). -/
@[dlmf 17.6.E23]
theorem heine_contiguous_three_term_a {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c] q) :
    q*(c-a)*qPhi [a/q, b] [c] q z+(1-a)*(c-a*b*z)*qPhi [a*q, b] [c] q
        z=(c*(1+q-a)-a*q+a^2*z-a*b*z)*qPhi [a, b] [c] q z := by
  have h0 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have hp := hasSum_qPhi_two_one_mul_q (a := a) (b := b) hq0 hq hz hd
  have h1 := (hasSum_qPhi_two_one (a := a/q) (b := b) hq0 hq hz hd).mul_left (q*(c-a))
  have hL := (h1.add (hp.mul_left c)).sub (hasSum_prependZero (hp.mul_left (a*b*z)))
  have hR := (h0.mul_left (c*(1+q-a)-a*q)).add (hasSum_prependZero (h0.mul_left ((a^2-a*b)*z)))
  have key := hL.unique (hR.congr_fun ?_)
  · linear_combination key
  intro n
  cases n with
  | zero => simp [prependZero,qPochhammer_one]; ring
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hd n
    have hcn : 1-c*q^n≠0 := fun h => hd c (by simp) n (by linear_combination -h)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_succ' (a/q),div_mul_cancel₀ _ hq0,qPochhammer_succ a q (n+1),
      qPochhammer_succ a q n,qPochhammer_succ b,qPochhammer_succ c,qPochhammer_succ q,pow_succ z]
    generalize qPochhammer a q n = A
    generalize qPochhammer b q n = B
    generalize qPochhammer c q n = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    simp only [pow_succ q n]
    generalize q^n = Q at hcn hqn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-c*Q = D1 at hcn ⊢
    field_simp
    simp only [← hD0,← hD1]
    ring

/-- Heine's three-term contiguous relation between `φ(;c/q)`, `φ(;cq)` and `φ(;c)` (DLMF
17.6.E24). -/
@[dlmf 17.6.E24]
theorem heine_contiguous_three_term_c {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [c/q] q) :
    (1-c)*(q-c)*(a*b*z-c)*qPhi [a, b] [c/q] q z+z*(c-a)*(c-b)*qPhi [a, b] [c*q] q
        z=(c-1)*(c*(q-c)+z*(c*a+c*b-a*b-a*b*q))*qPhi [a, b] [c] q z := by
  have hc := qDenominatorRegular_of_div_q hq0 hd
  have hc' := qDenominatorRegular_mul_q hc
  have h0 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hc
  have hm := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hd
  have hp := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hz hc'
  have hL := ((hasSum_prependZero (hm.mul_left ((1-c)*(q-c)*(a*b)*z))).sub
    (hm.mul_left ((1-c)*(q-c)*c))).add (hasSum_prependZero (hp.mul_left ((c-a)*(c-b)*z)))
  have hR := (h0.mul_left ((c-1)*(c*(q-c)))).add
    (hasSum_prependZero (h0.mul_left ((c-1)*(c*a+c*b-a*b-a*b*q)*z)))
  have key := hL.unique (hR.congr_fun ?_)
  · linear_combination key
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hc
  have hcq1 := one_sub_ne_zero_of_qDenominatorRegular hd
  intro n
  cases n with
  | zero => simp [prependZero]; ring
  | succ n =>
    simp only [prependZero]
    obtain ⟨c0,rfl⟩ : ∃ c0, c=c0*q := ⟨c/q,by field_simp⟩
    simp only [mul_div_cancel_right₀ _ hq0] at hd ⊢
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hd n
    have hc01 : 1-c0≠0 := one_sub_ne_zero_of_qDenominatorRegular hd
    have hcn : 1-c0*q^n≠0 := fun h => hd c0 (by simp) n (by linear_combination -h)
    have hcn' : 1-c0*q*q^n≠0 := fun h => hc (c0*q) (by simp) n (by linear_combination -h)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    rw [qPochhammer_mul_q hc1,qPochhammer_succ (c0*q),qPochhammer_succ c0,qPochhammer_mul_q hc01,
      qPochhammer_succ a,qPochhammer_succ b,qPochhammer_succ q,pow_succ z]
    generalize qPochhammer a q n = A
    generalize qPochhammer b q n = B
    generalize qPochhammer c0 q n = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    generalize q^n = Q at hcn hcn' hqn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-c0*q*Q = D1 at hcn' ⊢
    generalize hD2 : 1-c0*Q = D2 at hcn ⊢
    generalize hD3 : 1-c0*q = D3 at hc1 ⊢
    generalize hD4 : 1-c0 = D4 at hc01 ⊢
    field_simp
    simp only [← hD0,← hD1,← hD2,← hD3,← hD4]
    ring

/-- The `n`-th q-derivative of `z ↦ 2φ1(a,b;c;q,dz)` raises all parameters by `q^n` (DLMF
17.6.E25). -/
@[dlmf 17.6.E25]
theorem heine_qDerivative {a b c d q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖d*z‖<1)
    (hc : QDenominatorRegular [c] q) (n : ℕ) :
    qDerivIterate n q (fun w => qPhi [a,b] [c] q (w*d)) z=
      qPochhammerList [a, b] q n*d^n/(qPochhammer c q n*(1-q)^n)*qPhi [a*q^n, b*q^n]
          [c*q^n] q (d*z) :=
  qDerivIterate_qPhi_two_one hq0 hq hc n z hz

/-- The contiguous relation behind the weighted q-derivative:
`(1-u)φ(a,b;c;u) - (1-abu/c)φ(a,b;c;qu) = u(a-c)(b-c)/(c(1-c)) φ(a,b;cq;qu)`. -/
private lemma qPhi_two_one_weighted_step {a b c q u : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (hc0 : c≠0) (hc : QDenominatorRegular [c] q) (hu : ‖u‖<1) :
    (1-u)*qPhi [a,b] [c] q u-(1-a*b*u/c)*qPhi [a,b] [c] q (q*u) =
      u*(a-c)*(b-c)/(c*(1-c))*qPhi [a,b] [c*q] q (q*u) := by
  have hqu : ‖q*u‖<1 := by
    rw [norm_mul]
    calc ‖q‖*‖u‖ ≤ 1*‖u‖ := by gcongr
      _ < 1 := by linarith
  have h1 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hu hc
  have h2 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hqu hc
  have h3 := hasSum_qPhi_two_one (a := a) (b := b) hq0 hq hqu (qDenominatorRegular_mul_q hc)
  have hL := ((h1.sub (hasSum_prependZero (h1.mul_left u))).sub
    (h2.sub (hasSum_prependZero (h2.mul_left (a*b*u/c)))))
  have hR := hasSum_prependZero (h3.mul_left (u*(a-c)*(b-c)/(c*(1-c))))
  have e : (1-u)*qPhi [a,b] [c] q u-(1-a*b*u/c)*qPhi [a,b] [c] q (q*u) =
      qPhi [a,b] [c] q u-u*qPhi [a,b] [c] q u-
        (qPhi [a,b] [c] q (q*u)-a*b*u/c*qPhi [a,b] [c] q (q*u)) := by ring
  rw [e]
  refine hL.unique (hR.congr_fun ?_)
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hc
  intro n
  cases n with
  | zero => simp [prependZero]
  | succ n =>
    simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq (qDenominatorRegular_mul_q hc) n
    have hcn := qPochhammer_ne_zero_of_qDenominatorRegular hq hc n
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    have hcqn : 1-c*q^n≠0 := fun h => hc c (by simp) n (by linear_combination -h)
    have hcq : qPochhammer c q (n+1) = (1-c)*qPochhammer (c*q) q n := qPochhammer_succ' c q n
    rw [qPochhammer_succ a, qPochhammer_succ b, qPochhammer_succ q, hcq]
    rw [show qPochhammer c q n = qPochhammer c q (n+1)/(1-c*q^n) by
      rw [qPochhammer_succ]; field_simp, hcq]
    generalize qPochhammer a q n = A
    generalize qPochhammer b q n = B
    generalize qPochhammer (c*q) q n = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    rw [mul_pow, mul_pow, pow_succ u, pow_succ q]
    generalize q^n = Q at hqn hcqn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-c = D1 at hc1 ⊢
    generalize hD2 : 1-c*Q = D2 at hcqn ⊢
    field_simp
    simp only [← hD0, ← hD2]
    ring

/-- If `D_q F = G` off the origin near `0`, `F` is differentiable and `G` continuous at `0`, then
`F'(0) = G(0)`. -/
private lemma deriv_zero_eq_of_qDeriv {F G : ℂ → ℂ} {q : ℂ} (hq0 : q≠0) (hq1 : q≠1)
    (hF : DifferentiableAt ℂ F 0) (hG : ContinuousAt G 0)
    (h : ∀ᶠ w in 𝓝[≠] (0:ℂ), DLMF.QSeries.qDeriv q F w = G w) : deriv F 0 = G 0 := by
  have hs : Tendsto (fun t : ℂ => t⁻¹ • (F (0 + t) - F 0)) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hF.hasDerivAt)
  have hmap : Tendsto (fun w : ℂ => q*w) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h0 : Tendsto (fun w : ℂ => q*w) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun w : ℂ => q*w := by fun_prop
      simpa using hc.tendsto 0
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero hq0 hw
  have hs2 := hs.comp hmap
  have hq1' : (1:ℂ)-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hlim : Tendsto (fun w => DLMF.QSeries.qDeriv q F w) (𝓝[≠] 0) (𝓝 (deriv F 0)) := by
    have := (hs.sub (hs2.const_mul q)).div_const (1-q)
    rw [show (deriv F 0 - q*deriv F 0)/(1-q) = deriv F 0 by field_simp] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Function.comp_def, zero_add, smul_eq_mul, DLMF.QSeries.qDeriv]
    have hw' : w ≠ 0 := hw
    field_simp
    ring
  exact tendsto_nhds_unique (hlim.congr' h) (hG.tendsto.mono_left nhdsWithin_le_nhds)

/-- The right side of DLMF 17.6.26 after `k` q-derivatives. -/
private def heineWeighted (a b c q : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ((range k).prod (fun j => a-c*q^j))*((range k).prod (fun j => b-c*q^j))/
    (c^k*qPochhammer c q k*(1-q)^k)*qPochhammerInf (w*q^k) q/qPochhammerInf (a*b*w/c) q*
    qPhi [a,b] [c*q^k] q (w*q^k)

/-- Multiplication by a power of the base preserves denominator regularity. -/
private lemma qDenominatorRegular_mul_pow {c q : ℂ} (hc : QDenominatorRegular [c] q) (k : ℕ) :
    QDenominatorRegular [c*q^k] q := by
  intro x hx n
  simp only [List.mem_singleton] at hx
  subst hx
  simpa [pow_add, mul_assoc] using hc c (by simp) (k+n)

/-- One q-derivative step of the weighted series. -/
private lemma qDeriv_heineWeighted {a b c q w : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hc0 : c≠0)
    (hc : QDenominatorRegular [c] q) (hw0 : w≠0) (hw : ‖w‖<1)
    (hD : qPochhammerInf (a*b*w/c) q ≠ 0) (k : ℕ) :
    DLMF.QSeries.qDeriv q (heineWeighted a b c q k) w = heineWeighted a b c q (k+1) w := by
  have hck := qDenominatorRegular_mul_pow hc k
  have hqk : ‖q^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
  have hu : ‖w*q^k‖<1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hqk) hw
  have hstep := qPhi_two_one_weighted_step (a := a) (b := b) hq0 hq
    (mul_ne_zero hc0 (pow_ne_zero k hq0)) hck hu
  have hq1 : (1:ℂ)-q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hck
  have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hc k
  have hqk0 : q^k ≠ 0 := pow_ne_zero k hq0
  rw [qPochhammerInf_shift hq] at hD
  have hL : 1-a*b*w/c ≠ 0 := left_ne_zero_of_mul hD
  have hV : qPochhammerInf (a*b*w/c*q) q ≠ 0 := right_ne_zero_of_mul hD
  unfold DLMF.QSeries.qDeriv heineWeighted
  rw [show q*w*q^k = q*(w*q^k) by ring, show w*q^(k+1) = q*(w*q^k) by ring,
    show a*b*(q*w)/c = a*b*w/c*q by ring, show c*q^(k+1) = c*q^k*q by ring,
    qPochhammerInf_shift hq (a := w*q^k), qPochhammerInf_shift hq (a := a*b*w/c),
    prod_range_succ, prod_range_succ, qPochhammer_succ, pow_succ c, pow_succ (1-q),
    show w*q^k*q = q*(w*q^k) by ring]
  rw [show a*b*(w*q^k)/(c*q^k) = a*b*w/c by field_simp] at hstep
  generalize qPhi [a,b] [c*q^k] q (w*q^k) = P0 at hstep ⊢
  generalize qPhi [a,b] [c*q^k] q (q*(w*q^k)) = P1 at hstep ⊢
  generalize qPhi [a,b] [c*q^k*q] q (q*(w*q^k)) = P2 at hstep ⊢
  generalize qPochhammerInf (q*(w*q^k)) q = U
  generalize qPochhammerInf (a*b*w/c*q) q = V at hV ⊢
  generalize qPochhammer c q k = C at hcc ⊢
  generalize hDk : 1-c*q^k = D at hc1 hstep ⊢
  generalize 1-a*b*w/c = L at hL hstep ⊢
  set X := (∏ j ∈ Finset.range k, (a - c * q ^ j)) * ∏ j ∈ Finset.range k, (b - c * q ^ j)
  have e : (X/(c^k*C*(1-q)^k)*((1-w*q^k)*U)/(L*V)*P0-X/(c^k*C*(1-q)^k)*U/V*P1)/((1-q)*w) =
      X/(c^k*C*(1-q)^k)*U/(L*V*((1-q)*w))*((1-w*q^k)*P0-L*P1) := by
    field_simp
  rw [e, hstep]
  field_simp
  simp only [X]
  ring

/-- The weighted series is differentiable on the disc away from the zeros of `(abw/c;q)_∞`. -/
private lemma differentiableAt_heineWeighted {a b c q w : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (hc : QDenominatorRegular [c] q) (hw : ‖w‖<1) (hD : qPochhammerInf (a*b*w/c) q ≠ 0)
    (k : ℕ) : DifferentiableAt ℂ (heineWeighted a b c q k) w := by
  have hck := qDenominatorRegular_mul_pow hc k
  have hqk : ‖q^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
  have hu : ‖w*q^k‖<1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hqk) hw
  have hP : ∀ x, DifferentiableAt ℂ (fun y => qPochhammerInf y q) x :=
    differentiable_qPochhammerInf_left hq
  have hphi : DifferentiableAt ℂ (fun y => qPhi [a,b] [c*q^k] q y) (w*q^k) :=
    (qPhi_analytic_disc (a := [a,b]) hq0 hq hck (by simp) _ hu).differentiableAt
  unfold heineWeighted
  have h1 : DifferentiableAt ℂ (fun y => qPhi [a,b] [c*q^k] q (y*q^k)) w :=
    hphi.comp (f := fun y : ℂ => y*q^k) w (differentiableAt_id.mul_const _)
  have h2 : DifferentiableAt ℂ (fun y => qPochhammerInf (a*b*y/c) q) w :=
    (hP _).comp (f := fun y : ℂ => a*b*y/c) w (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun y => qPochhammerInf (y*q^k) q) w :=
    (hP _).comp (f := fun y : ℂ => y*q^k) w (by fun_prop)
  exact (((differentiableAt_const _).mul h3).div h2 hD).mul h1

/-- The `n`-th q-derivative of `2φ1` weighted by the ratio of infinite products
`(z;q)_∞/(abz/c;q)_∞` (DLMF 17.6.E26). -/
@[dlmf 17.6.E26]
theorem heine_weighted_qDerivative {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1) (hc0 : c≠0)
    (hc : QDenominatorRegular [c] q) (hD : qPochhammerInf (a*b*z/c) q≠0) (n : ℕ) :
    qDerivIterate n q (fun w => qPochhammerInf w q/qPochhammerInf (a*b*w/c) q*qPhi [a,b] [c] q w) z=
      ((range n).prod (fun j => a-c*q^j))*((range n).prod (fun j => b-c*q^j))/
        (c^n*qPochhammer c q n*(1-q)^n)*qPochhammerInf (z*q^n) q/qPochhammerInf (a*b*z/c) q*
        qPhi [a,b] [c*q^n] q (z*q^n) := by
  set S : Set ℂ := {w | ‖w‖<1 ∧ qPochhammerInf (a*b*w/c) q ≠ 0} with hS
  have hcont : Continuous fun w : ℂ => qPochhammerInf (a*b*w/c) q :=
    (differentiable_qPochhammerInf_left hq).continuous.comp (by fun_prop)
  have hSo : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_ne_fun hcont continuous_const)
  have hSq : ∀ w ∈ S, q*w ∈ S := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      calc ‖q‖*‖w‖ ≤ 1*‖w‖ := by gcongr
        _ < 1 := by linarith [hw.1]
    · have h := hw.2
      rw [qPochhammerInf_shift hq] at h
      rw [show a*b*(q*w)/c = a*b*w/c*q by ring]
      exact right_ne_zero_of_mul h
  have h0S : (0:ℂ) ∈ S := ⟨by simp, by simp [qPochhammerInf]⟩
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have key : ∀ m : ℕ, ∀ w ∈ S,
      qDerivIterate m q (heineWeighted a b c q 0) w = heineWeighted a b c q m w := by
    intro m
    induction m with
    | zero => intro w _; rfl
    | succ m ih =>
      intro w hw
      rw [qDerivIterate, Function.iterate_succ_apply', ← qDerivIterate]
      by_cases hw0 : w = 0
      · subst hw0
        rw [qDerivExtended_zero]
        have hev : qDerivIterate m q (heineWeighted a b c q 0) =ᶠ[𝓝 0]
            heineWeighted a b c q m := by
          filter_upwards [hSo.mem_nhds h0S] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        refine deriv_zero_eq_of_qDeriv hq0 hq1
          (differentiableAt_heineWeighted hq0 hq hc h0S.1 h0S.2 m)
          (differentiableAt_heineWeighted hq0 hq hc h0S.1 h0S.2 (m+1)).continuousAt ?_
        filter_upwards [nhdsWithin_le_nhds (hSo.mem_nhds h0S), self_mem_nhdsWithin]
          with w hw hw0
        exact qDeriv_heineWeighted hq0 hq hc0 hc hw0 hw.1 hw.2 m
      · rw [qDerivExtended_of_ne_zero hw0, DLMF.QSeries.qDeriv, ih w hw, ih (q*w) (hSq w hw)]
        exact qDeriv_heineWeighted hq0 hq hc0 hc hw0 hw.1 hw.2 m
  have hf : (fun w => qPochhammerInf w q/qPochhammerInf (a*b*w/c) q*qPhi [a,b] [c] q w) =
      heineWeighted a b c q 0 := by
    funext w
    simp [heineWeighted, qPochhammer_zero]
  rw [hf]
  exact key n z ⟨hz, hD⟩

/-- The second-order q-differential equation satisfied by `2φ1(a,b;c;q,z)` (DLMF 17.6.E27). -/
@[dlmf 17.6.E27]
theorem heine_qDifferentialEquation {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hc : QDenominatorRegular [c] q) :
    let F := fun w => qPhi [a,b] [c] q w
    z*(c-a*b*q*z)*qDerivIterate 2 q F z+
      ((1-c)/(1-q)+((1-a)*(1-b)-(1-a*b*q))/(1-q)*z)*qDerivExtended q F z-
      (1-a)*(1-b)/(1-q)^2*F z=0 := by
  intro F
  have hF : F=fun w => qPhi [a,b] [c] q (w*1) := funext fun w => by simp [F]
  have hz' : ‖1*z‖<1 := by simpa using hz
  have hD1 : qDerivExtended q F z=qDerivIterate 1 q F z := rfl
  rw [hD1, hF, qDerivIterate_qPhi_two_one hq0 hq hc 1 z hz',
      qDerivIterate_qPhi_two_one hq0 hq hc 2 z hz']
  simp only [mul_one,one_mul,one_pow]
  have h0 := hasSum_qPhi_two_one_shift (a := a) (b := b) hq0 hq hz hc 0
  have h1 := hasSum_qPhi_two_one_shift (a := a) (b := b) hq0 hq hz hc 1
  have h2 := hasSum_qPhi_two_one_shift (a := a) (b := b) hq0 hq hz hc 2
  set S0 := qPochhammer a q 0*qPochhammer b q 0/qPochhammer c q 0*qPhi [a*q^0,b*q^0] [c*q^0] q z
  set S1 := qPochhammer a q 1*qPochhammer b q 1/qPochhammer c q 1*qPhi [a*q^1,b*q^1] [c*q^1] q z
  set S2 := qPochhammer a q 2*qPochhammer b q 2/qPochhammer c q 2*qPhi [a*q^2,b*q^2] [c*q^2] q z
  have hL := ((((hasSum_prependZero (h2.mul_left (c*z))).sub
    (hasSum_prependZero (hasSum_prependZero (h2.mul_left (a*b*q*z^2))))).add
    (h1.mul_left (1-c))).add (hasSum_prependZero (h1.mul_left (((1-a)*(1-b)-(1-a*b*q))*z)))).sub
    (h0.mul_left ((1-a)*(1-b)))
  have hq1 : (1:ℂ)-q≠0 := one_sub_ne_zero_of_norm_lt_one hq
  have hc1 := one_sub_ne_zero_of_qDenominatorRegular hc
  have hcq : 1-c*q≠0 := one_sub_ne_zero_of_qDenominatorRegular (qDenominatorRegular_mul_q hc)
  have key := hL.unique (hasSum_zero.congr_fun ?_)
  · have e : z*(c-a*b*q*z)*(qPochhammerList [a,b] q 2/(qPochhammer c q 2*(1-q)^2)*
        qPhi [a*q^2,b*q^2] [c*q^2] q z)+((1-c)/(1-q)+((1-a)*(1-b)-(1-a*b*q))/(1-q)*z)*
        (qPochhammerList [a,b] q 1/(qPochhammer c q 1*(1-q)^1)*qPhi [a*q^1,b*q^1] [c*q^1] q z)-
        (1-a)*(1-b)/(1-q)^2*qPhi [a,b] [c] q z=
        (c*z*S2-a*b*q*z^2*S2+(1-c)*S1+((1-a)*(1-b)-(1-a*b*q))*z*S1-(1-a)*(1-b)*S0)/(1-q)^2 := by
      simp only [S0,S1,S2,qPochhammerList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_zero,qPochhammer_zero]
      field_simp
      ring
    rw [e,key,zero_div]
  intro n
  rcases n with _ | _ | n
  · simp [prependZero,qPochhammer_one]
    field_simp
    ring
  · simp [prependZero]
    simp only [qPochhammer_succ _ _ 1,qPochhammer_one,pow_one]
    generalize hD0 : 1-q = D0 at hq1 ⊢
    generalize hD1 : 1-c = D1 at hc1 ⊢
    generalize hD2 : 1-c*q = D2 at hcq ⊢
    field_simp
    simp only [← hD0,← hD1,← hD2]
    ring
  · simp only [prependZero]
    have hcc := qPochhammer_ne_zero_of_qDenominatorRegular hq hc (n+2)
    have hqq := qPochhammer_self_ne_zero hq n
    have hqn : 1-q*q^n≠0 := by simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n
    have hqn1 : 1-q*q^(n+1)≠0 := by
      simpa [pow_succ,mul_comm] using qPochhammerInf_pow_succ_ne_zero hq (n+1)
    have hcn : 1-c*q^(n+2)≠0 := fun h => hc c (by simp) (n+2) (by linear_combination -h)
    rw [show n+1+2=(n+2)+1 by ring,show n+1+1=n+2 by ring,Nat.add_zero,
      qPochhammer_succ a q (n+2),qPochhammer_succ b q (n+2),qPochhammer_succ c q (n+2),
      qPochhammer_succ q q (n+1),qPochhammer_succ q q n]
    generalize qPochhammer a q (n+2) = A
    generalize qPochhammer b q (n+2) = B
    generalize qPochhammer c q (n+2) = C at hcc ⊢
    generalize qPochhammer q q n = P at hqq ⊢
    rw [pow_succ z (n+1),pow_succ z n,show q^(n+2)=q^n*q*q by ring,show q^(n+1)=q^n*q by ring] at *
    generalize q^n = Q at hqn hqn1 hcn ⊢
    generalize hD0 : 1-q*Q = D0 at hqn ⊢
    generalize hD1 : 1-q*(Q*q) = D1 at hqn1 ⊢
    generalize hD2 : 1-c*(Q*q*q) = D2 at hcn ⊢
    field_simp
    simp only [← hD0,← hD1,← hD2]
    ring

/-- As `q → 1⁻`, the coefficients of Heine's q-differential equation tend to those of the Gauss
hypergeometric equation. -/
theorem heine_qDifferentialEquation_classical_coefficients (a b c z : ℂ) :
    Tendsto (fun q : ℝ =>
      (z*((q:ℂ)^c-(q:ℂ)^(a+b+1)*z),
       (1-(q:ℂ)^c)/(1-q)+((1-(q:ℂ)^a)*(1-(q:ℂ)^b)-(1-(q:ℂ)^(a+b+1)))/(1-q)*z,
       -(1-(q:ℂ)^a)*(1-(q:ℂ)^b)/(1-q)^2))
      (𝓝[<] 1) (𝓝 (z*(1-z),c-(a+b+1)*z,-a*b)) := by
  have hc := tendsto_ofReal_cpow_one c
  have habc := tendsto_ofReal_cpow_one (a+b+1)
  have hb1 := tendsto_ofReal_cpow_one b
  have nc := tendsto_qNumber_one c
  have na := tendsto_qNumber_one a
  have nb := tendsto_qNumber_one b
  have nabc := tendsto_qNumber_one (a+b+1)
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · have h := (hc.sub (habc.mul_const z)).const_mul z
    simpa using h
  · have h := nc.add (((na.mul ((tendsto_const_nhds (x := (1:ℂ))).sub hb1)).sub nabc).mul_const z)
    simp only [sub_self,mul_zero,zero_sub] at h
    convert h using 2 with q
    · by_cases hq : (1:ℂ)-q=0
      · simp [hq]
      field_simp
    · ring
  · have h := (na.mul nb).neg
    convert h using 2 with q
    · by_cases hq : (1:ℂ)-q=0
      · simp [hq]
      field_simp
    · ring

/-- A uniform bound for `1/(q;q)_n`, `|q| < 1`. -/
theorem exists_norm_inv_qPochhammer_self_le {Q : ℂ} (hQ : ‖Q‖<1) :
    ∃ K, ∀ n, ‖(qPochhammer Q Q n)⁻¹‖ ≤ K := by
  have hI : qPochhammerInf Q Q ≠ 0 := qPochhammerInf_ne_zero hQ fun n => by
    simpa [pow_succ, mul_comm] using qPochhammerInf_pow_succ_ne_zero hQ n
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ ((tendsto_qPochhammer hQ).inv₀ hI))
  exact ⟨K, fun n => hK _ ⟨n, rfl⟩⟩

/-- A bound `‖(x;q)_n/(q;q)_n‖ ≤ M`, uniform in `n`. -/
private lemma exists_norm_qPochhammer_div_le {x q : ℂ} (hq : ‖q‖<1) :
    ∃ M, 0 ≤ M ∧ ∀ n, ‖qPochhammer x q n/qPochhammer q q n‖ ≤ M := by
  obtain ⟨K, hK⟩ := exists_norm_inv_qPochhammer_self_le hq
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨Real.exp (‖x‖/(1-‖q‖))*K, by positivity, fun n => ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul (norm_qPochhammer_le_exp hq n) (hK n) (norm_nonneg _) (by positivity)

/-- Jackson integral representation of `2φ1(q^a,q^b;q^c;q,z)`, the q-analogue of Euler's integral
(DLMF 17.6.E28). -/
@[dlmf 17.6.E28]
theorem heine_jackson_integral {q : ℝ} (hq0 : 0<q) (hq1 : q<1) {a b c z : ℂ}
    (hb : 0<b.re) (hz : ‖z‖<1)
    (hc : QDenominatorRegular [(q:ℂ)^c,(q:ℂ)^(c-b)] q) :
    qPhi [(q:ℂ)^a,(q:ℂ)^b] [(q:ℂ)^c] q z=
      qGamma q c/(qGamma q b*qGamma q (c-b))*
      jacksonIntegral q 1 (fun t =>
          t^(b-1)*qPochhammerOrder (t*q) q (c-b-1)/qPochhammerOrder (z*t) q a) := by
  have hqc0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqn : ‖(q:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hq1c : (1:ℂ)-q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hqn
  have hnpow : ∀ s : ℂ, ‖(q:ℂ)^s‖ = q^s.re := fun s => Complex.norm_cpow_eq_rpow_re_of_pos hq0 s
  set A := (q:ℂ)^a with hA
  set B := (q:ℂ)^b with hB
  set C := (q:ℂ)^c with hC
  set E := (q:ℂ)^(c-b) with hE
  have hBn : ‖B‖ < 1 := by rw [hB, hnpow]; exact Real.rpow_lt_one hq0.le hq1 hb
  have hEB : E*B = C := by rw [hE, hB, hC, ← Complex.cpow_add _ _ hqc0]; ring_nf
  have hqE : (q:ℂ)*(q:ℂ)^(c-b-1) = E := by
    rw [hE, show c-b = (c-b-1)+1 by ring, Complex.cpow_add _ _ hqc0, Complex.cpow_one]; ring_nf
  have hCf : ∀ k : ℕ, 1-C*(q:ℂ)^k ≠ 0 := fun k h => hc C (by simp) k (by linear_combination -h)
  have hEf : ∀ k : ℕ, 1-E*(q:ℂ)^k ≠ 0 := fun k h => hc E (by simp) k (by linear_combination -h)
  have hCI : qPochhammerInf C q ≠ 0 := qPochhammerInf_ne_zero hqn hCf
  have hEI : qPochhammerInf E q ≠ 0 := qPochhammerInf_ne_zero hqn hEf
  have hBI : qPochhammerInf B q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hBn hqn
  have hQI : qPochhammerInf (q:ℂ) q ≠ 0 := qPochhammerInf_ne_zero hqn fun n => by
    simpa [pow_succ, mul_comm] using qPochhammerInf_pow_succ_ne_zero hqn n
  have hqpow : ∀ n : ℕ, ‖(q:ℂ)^n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqn.le
  have hzq : ∀ n : ℕ, ‖z*(q:ℂ)^n‖ < 1 := fun n => by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hqpow n)) hz
  -- the double family
  set g : ℕ → ℕ → ℂ := fun n m => qPochhammer E q n/qPochhammer (q:ℂ) q n*B^n*
    (qPochhammer A q m/qPochhammer (q:ℂ) q m*(z*(q:ℂ)^n)^m) with hg
  obtain ⟨M1, hM1, hM1'⟩ := exists_norm_qPochhammer_div_le (x := E) hqn
  obtain ⟨M2, hM2, hM2'⟩ := exists_norm_qPochhammer_div_le (x := A) hqn
  have hgs : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded ((((summable_geometric_of_lt_one (norm_nonneg _) hBn).mul_left
      M1).mul_of_nonneg ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left M2)
      (fun _ => by positivity) (fun _ => by positivity))) ?_
    rintro ⟨n, m⟩
    simp only [Function.uncurry_apply_pair, hg, norm_mul, norm_pow]
    have h1 := hM1' n
    have h2 := hM2' m
    have h3 : ‖z‖*‖(q:ℂ)‖^n ≤ ‖z‖ := by
      have := hqpow n; rw [norm_pow] at this
      exact mul_le_of_le_one_right (norm_nonneg _) this
    refine le_trans (b := M1*‖B‖^n*(M2*‖z‖^m)) ?_ le_rfl
    gcongr
  -- the inner sums
  have hrow : ∀ n : ℕ, ∑' m, g n m = qPochhammer E q n/qPochhammer (q:ℂ) q n*B^n*
      (qPochhammerInf (A*(z*(q:ℂ)^n)) q/qPochhammerInf (z*(q:ℂ)^n) q) := by
    intro n
    simp only [hg]
    rw [tsum_mul_left, q_binomial_theorem hqn (hzq n)]
  have hcol : ∀ m : ℕ, ∑' n, g n m = qPochhammer A q m/qPochhammer (q:ℂ) q m*z^m*
      (qPochhammerInf (C*(q:ℂ)^m) q/qPochhammerInf (B*(q:ℂ)^m) q) := by
    intro m
    have hBm : ‖B*(q:ℂ)^m‖ < 1 := by
      rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hqpow m)) hBn
    have h := q_binomial_theorem (a := E) hqn hBm
    rw [← mul_assoc, hEB] at h
    rw [h, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hg]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m n]
    ring
  -- the integrand at the lattice points
  have hterm : ∀ n : ℕ, (fun t : ℂ => t^(b-1)*qPochhammerOrder (t*q) q (c-b-1)/
      qPochhammerOrder (z*t) q a) (1*(q:ℂ)^n)*(q:ℂ)^n =
      qPochhammerInf (q:ℂ) q/qPochhammerInf E q*∑' m, g n m := by
    intro n
    have hqn0 : (q:ℂ)^n ≠ 0 := pow_ne_zero n hqc0
    have hpow : ((q:ℂ)^n)^(b-1) = ((q:ℂ)^(b-1))^n := by
      rw [Complex.cpow_def_of_ne_zero hqn0, Complex.cpow_def_of_ne_zero hqc0,
        ← Complex.exp_nat_mul, ← Complex.ofReal_pow, ← Complex.ofReal_log (pow_pos hq0 n).le,
        Real.log_pow, ← Complex.ofReal_log hq0.le]
      push_cast
      ring_nf
    have hBq : (q:ℂ)^(b-1)*(q:ℂ) = B := by
      rw [hB, show b = (b-1)+1 by ring, Complex.cpow_add _ _ hqc0, Complex.cpow_one]; ring_nf
    have hEn : qPochhammer E q n ≠ 0 := qPochhammer_ne_zero_of_factors hqn hEf n
    have hQn := qPochhammer_self_ne_zero hqn n
    have hZ : qPochhammerInf (z*(q:ℂ)^n) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (hzq n) hqn
    have h1 : qPochhammerInf ((q:ℂ)^n*q) q = qPochhammerInf (q:ℂ) q/qPochhammer (q:ℂ) q n := by
      rw [qPochhammerInf_mul_qPochhammer hqn (a := (q:ℂ)) n]; field_simp
    have h2 : qPochhammerInf ((q:ℂ)^n*q*(q:ℂ)^(c-b-1)) q =
        qPochhammerInf E q/qPochhammer E q n := by
      rw [qPochhammerInf_mul_qPochhammer hqn (a := E) n,
        show (q:ℂ)^n*q*(q:ℂ)^(c-b-1) = E*(q:ℂ)^n by rw [← hqE]; ring]
      field_simp
    rw [hrow]
    simp only [qPochhammerOrder, one_mul]
    rw [hpow, h1, h2, show z*(q:ℂ)^n*A = A*(z*(q:ℂ)^n) by ring]
    have hB' : ((q:ℂ)^(b-1))^n = B^n/(q:ℂ)^n := by rw [← hBq, mul_pow]; field_simp
    rw [hB']
    generalize qPochhammerInf (A*(z*(q:ℂ)^n)) q = X
    generalize qPochhammerInf (z*(q:ℂ)^n) q = Y at hZ ⊢
    field_simp
  have hC1 : QDenominatorRegular [C] q := fun x hx n => hc x (by simp at hx ⊢; exact Or.inl hx) n
  rw [(hasSum_qPhi_two_one (a := A) (b := B) hqc0 hqn hz hC1).tsum_eq.symm, jacksonIntegral,
    tsum_congr hterm, tsum_mul_left, ← hgs.tsum_comm, tsum_congr hcol, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hCm : qPochhammer C q m ≠ 0 := qPochhammer_ne_zero_of_factors hqn hCf m
  have hBm : qPochhammer B q m ≠ 0 := qPochhammer_ne_zero_of_factors hqn
    (fun j => one_sub_mul_pow_ne_zero_of_norm hBn hqn j) m
  have hQm := qPochhammer_self_ne_zero hqn m
  have hPC : qPochhammerInf (C*(q:ℂ)^m) q = qPochhammerInf C q/qPochhammer C q m := by
    rw [qPochhammerInf_mul_qPochhammer hqn (a := C) m]; field_simp
  have hPB : qPochhammerInf (B*(q:ℂ)^m) q = qPochhammerInf B q/qPochhammer B q m := by
    rw [qPochhammerInf_mul_qPochhammer hqn (a := B) m]; field_simp
  rw [hPC, hPB]
  unfold qGamma
  have hpw : (1-(q:ℂ))^(1-b)*(1-(q:ℂ))^(1-(c-b)) = (1-(q:ℂ))^(1-c)*(1-(q:ℂ)) := by
    rw [← Complex.cpow_add _ _ hq1c]
    conv_rhs => rw [show (1-(q:ℂ))^(1-c)*(1-q) = (1-(q:ℂ))^(1-c)*(1-q)^(1:ℂ) by
      rw [Complex.cpow_one]]
    rw [← Complex.cpow_add _ _ hq1c]
    ring_nf
  have hc1 : ∀ s : ℂ, (1-(q:ℂ))^s ≠ 0 := fun s => by simp [hq1c]
  have hr1 := hc1 (1-b)
  have hr2 := hc1 (1-(c-b))
  have hr3 := hc1 (1-c)
  rw [← hB, ← hC, ← hE]
  have key : (1-(q:ℂ))^(1-b)*(1-(q:ℂ))^(1-(c-b)) / (1-(q:ℂ))^(1-c) = 1-q := by
    rw [hpw]; field_simp
  generalize (1-(q:ℂ))^(1-b) = X1 at hr1 key ⊢
  generalize (1-(q:ℂ))^(1-(c-b)) = X2 at hr2 key ⊢
  generalize (1-(q:ℂ))^(1-c) = X3 at hr3 key ⊢
  rw [← key]
  generalize qPochhammerInf C q = PC at hCI ⊢
  generalize qPochhammerInf B q = PB at hBI ⊢
  generalize qPochhammerInf E q = PE at hEI ⊢
  generalize qPochhammerInf (q:ℂ) q = PQ at hQI ⊢
  field_simp

/-- The q-Mellin–Barnes integral representation of `2φ1(a,b;c;q,z)` (DLMF 17.6.E29): for a real
base `0 < q < 1`, `0 < |z| < 1` with `|arg(-z)| < π`, `c` off the lattice `q^{-n}`, and a `C¹`
contour `L` with vertical tails that separates the poles `a q^s, b q^s ∈ q^{-ℕ}` from the poles
`s ∈ ℕ` and stays a positive distance from both sets, the kernel
`(q^{1+s}, c q^s; q)_∞ / (a q^s, b q^s; q)_∞ · π (-z)^s / sin(π s)` is integrable along `L` and
`2φ1(a,b;c;q,z) = -(a,b;q)_∞ / (2πi (q,c;q)_∞) ∫_L (kernel) ds`.

DLMF states 17.6.29 under the chapter convention `|q| < 1` (§17.1); the formula needs a real
base. For non-real `q` the factor `q^s` grows exponentially along a vertical line, so the kernel
is not integrable (for `q = i/2`, `a = b = 0`, `c = 3/10`, `z = 1/2` the numerator
`(q^{1+s}, c q^s; q)_∞` grows like `exp(const · t²)` along `s = -1/2 + it`). -/
@[dlmf 17.6.E29 "condition 0 < q < 1 added; DLMF has |q| < 1"]
theorem heine_mellin_barnes {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b c z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) (harg : |Complex.arg (-z)| < π) (hc : QDenominatorRegular [c] q)
    (L : ℝ → ℂ) (hL : ContDiff ℝ 1 L) (htail : Complex.HasVerticalTails L)
    (hsep : Complex.SeparatesPoleSets L (qHeineBarnesLeft a b q) qHeineBarnesRight)
    (hleft : Complex.StaysAwayFrom L (qHeineBarnesLeft a b q))
    (hright : Complex.StaysAwayFrom L qHeineBarnesRight) :
    Integrable (fun t : ℝ => qHeineBarnesKernel a b c q z (L t) * deriv L t) ∧
    qPhi [a, b] [c] q z = -1 / (2 * π * I) * qPochhammerListInf [a, b] q /
      qPochhammerListInf [(q : ℂ), c] q *
      ∫ t : ℝ, qHeineBarnesKernel a b c q z (L t) * deriv L t := by
  sorry

/-- The one-phi-zero product gives continuation of the actual series germ from zero. -/
theorem one_phi_zero_continues {a q : ℂ} (hq : ‖q‖<1) :
    AnalyticOnNhd ℂ (qOnePhiZeroContinuation a q) {z | qPochhammerInf z q≠0} ∧
    (qPhi [a] [] q=ᶠ[𝓝 0] qOnePhiZeroContinuation a q) ∧
    TauCeti.ContinuesInside (qPhi [a] [] q) {z | qPochhammerInf z q≠0} 0 := by
  have hF := one_phi_zero_continuation_analytic (a := a) hq
  have hcont : Continuous (fun z : ℂ => qPochhammerInf z q) :=
    continuousOn_univ.mp (qPochhammerInf_analytic hq).continuousOn
  have hU : IsOpen {z : ℂ | qPochhammerInf z q≠0} := isOpen_ne_fun hcont continuous_const
  have h0 : (0:ℂ)∈{z : ℂ | qPochhammerInf z q≠0} := by simp [qPochhammerInf]
  have heq : qPhi [a] [] q=ᶠ[𝓝 0] qOnePhiZeroContinuation a q := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    simpa only [qOnePhiZeroContinuation] using one_phi_zero (a := a) hq (by simpa using hz)
  exact ⟨hF,heq,qPhi_continuesInside_of_eq hU hF heq⟩

/-- The cleared terms `(A;q)_m (B;q)_m/(q;q)_m z^m (xq^m;q)_∞` of `₂φ₁(A,B;x;q,z) (x;q)_∞`. -/
private noncomputable def clearedTwoOneTerm (A B q z x : ℂ) (m : ℕ) : ℂ :=
  qPochhammer A q m*qPochhammer B q m/qPochhammer q q m*z^m*qPochhammerInf (x*q^m) q

/-- `₂φ₁(A,B;x;q,z) (x;q)_∞` as the series of cleared terms. -/
private lemma qPhi_two_one_mul_qPochhammerInf {A B x q z : ℂ} (hq : ‖q‖<1)
    (hx : QDenominatorRegular [x] q) :
    qPhi [A,B] [x] q z*qPochhammerInf x q = ∑' m, clearedTwoOneTerm A B q z x m := by
  rw [qPhi, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have hxm : qPochhammer x q m ≠ 0 := qPochhammer_ne_zero_of_factors hq
    (fun j h => hx x (by simp) j (sub_eq_zero.mp h).symm) m
  have hqm := qPochhammer_self_ne_zero hq m
  simp only [qPhiTerm, qPhiExponent, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
  rw [qPochhammerInf_mul_qPochhammer hq m, clearedTwoOneTerm]
  norm_num
  field_simp

/-- The cleared series is continuous in the lower parameter. -/
private lemma continuousAt_tsum_clearedTwoOneTerm {A B q z x₀ : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1) :
    ContinuousAt (fun x => ∑' m, clearedTwoOneTerm A B q z x m) x₀ := by
  obtain ⟨K, hK⟩ := exists_norm_inv_qPochhammer_self_le hq
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set R := ‖x₀‖+1
  set u : ℕ → ℝ := fun m => Real.exp (‖A‖/(1-‖q‖))*Real.exp (‖B‖/(1-‖q‖))*K*
    ‖z‖^m*Real.exp (R/(1-‖q‖))
  have hu : Summable u :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left _).mul_right _
  have hcont : ContinuousOn (fun x => ∑' m, clearedTwoOneTerm A B q z x m)
      (Metric.closedBall 0 R) := by
    refine continuousOn_tsum (fun m => ?_) hu fun m x hx => ?_
    · exact (continuous_const.mul ((differentiable_qPochhammerInf_left hq).continuous.comp
        (continuous_id.mul continuous_const))).continuousOn
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hq1 : 0 < 1-‖q‖ := by linarith
      have h1 : ‖qPochhammerInf (x*q^m) q‖ ≤ Real.exp (R/(1-‖q‖)) := by
        refine (norm_qPochhammerInf_le_exp hq).trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right ?_ hq1.le))
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq.le)).trans hx
      simp only [clearedTwoOneTerm, u, div_eq_mul_inv, norm_mul, norm_pow] at h1 ⊢
      gcongr
      · exact norm_qPochhammer_le_exp hq m
      · exact norm_qPochhammer_le_exp hq m
      · exact hK m
  exact hcont.continuousAt (mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp [R]))
    Metric.ball_subset_closedBall)

/-- The Jackson representation at Gamma-factor poles is its regular-parameter limit. -/
@[dlmf 17.6.E28]
theorem heine_jackson_parameter_limit {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    {a b c₀ z : ℂ} (hb : 0<b.re) (hz : ‖z‖<1)
    (hc₀ : QDenominatorRegular [(q:ℂ)^c₀] q) :
    Tendsto (fun c : ℂ => qHeineJacksonValue q a b c z)
      (𝓝[{c : ℂ | QDenominatorRegular [(q:ℂ)^c,(q:ℂ)^(c-b)] q}] c₀)
      (𝓝 (qPhi [(q:ℂ)^a,(q:ℂ)^b] [(q:ℂ)^c₀] q z)) := by
  have hqc0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqn : ‖(q:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  set h : ℂ → ℂ := fun c => (∑' m, clearedTwoOneTerm ((q:ℂ)^a) ((q:ℂ)^b) q z ((q:ℂ)^c) m)/
    qPochhammerInf ((q:ℂ)^c) q with hh
  have hreg : ∀ c : ℂ, QDenominatorRegular [(q:ℂ)^c] q →
      qPhi [(q:ℂ)^a,(q:ℂ)^b] [(q:ℂ)^c] q z = h c := by
    intro c hc
    have hI : qPochhammerInf ((q:ℂ)^c) q ≠ 0 := qPochhammerInf_ne_zero hqn
      fun k e => hc ((q:ℂ)^c) (by simp) k (by linear_combination -e)
    rw [hh, eq_div_iff hI, qPhi_two_one_mul_qPochhammerInf hqn hc]
  have hpow : Continuous fun c : ℂ => (q:ℂ)^c := by
    have : NeZero (q:ℂ) := ⟨hqc0⟩; exact continuous_const_cpow (q:ℂ)
  have hI0 : qPochhammerInf ((q:ℂ)^c₀) q ≠ 0 := qPochhammerInf_ne_zero hqn
      fun k e => hc₀ ((q:ℂ)^c₀) (by simp) k (by linear_combination -e)
  have hcont : ContinuousAt h c₀ :=
    (((continuousAt_tsum_clearedTwoOneTerm hqn hz).comp hpow.continuousAt).div
      (((differentiable_qPochhammerInf_left hqn).continuous.comp hpow).continuousAt) hI0)
  rw [hreg c₀ hc₀]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [qHeineJacksonValue, ← heine_jackson_integral hq0 hq1 hb hz hc]
  exact (hreg c fun x hx k => hc x (by simp at hx ⊢; exact Or.inl hx) k).symm

end DLMF.QHypergeometric
