/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Creative telescoping for finite and infinite supports

Andrews, Askey and Roy, *Special Functions*, §3.11, pp. 166–172.
The finite theorem uses finite support. The infinite theorem states ordered
convergence and the two boundary limits separately, without replacing a
conditionally convergent sum by an unconditional sum.
The finite-support and interval telescope identities are used directly from Mathlib.
-/

@[expose] public section

open Finset Filter

namespace Finset

/-- A finitely supported telescoping certificate gives a recurrence of the definite sums.
Andrews–Askey–Roy, *Special Functions*, §3.11, pp. 166–172
(synopsis AAR-3.10–3.12). Order one with coefficients `(-1,1)` is the WZ
constant-sum theorem. -/
theorem sum_finsum_eq_zero_of_telescoping_certificate
    {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (r : ℕ) (P : ℕ → Fin (r + 1) → K) (F G : ℕ → ℤ → E)
    (hF : ∀ n, (Function.support (F n)).Finite)
    (hG : ∀ n, (Function.support (G n)).Finite)
    (hcert : ∀ (n : ℕ) (k : ℤ),
      ∑ j : Fin (r + 1), P n j • F (n + j.val) k = G n (k + 1) - G n k) (n : ℕ) :
    ∑ j : Fin (r + 1), P n j • (∑ᶠ k : ℤ, F (n + j.val) k) = 0 := by
  classical
  simp_rw [smul_finsum' _ (hF _)]
  rw [sum_finsum_comm univ (fun j k => P n j • F (n + j.val) k)
    (fun j _ => (hF (n + j.val)).subset
      (Function.support_smul_subset_right (fun _ => P n j) (F (n + j.val))))]
  simp_rw [hcert]
  have hshift : (Function.support (fun k : ℤ => G n (k + 1))).Finite := by
    exact (hG n).preimage (Equiv.addRight (1 : ℤ)).injective.injOn
  have hg : (∑ᶠ k : ℤ, G n (k + 1)) = ∑ᶠ k : ℤ, G n k := by
    simpa only [Equiv.coe_addRight] using finsum_comp_equiv (f := G n) (Equiv.addRight 1)
  rw [finsum_sub_distrib hshift (hG n), hg, sub_self]

/-- An infinite telescoping certificate gives the sum recurrence when each ordered
symmetric partial sum converges and the total boundary difference tends to zero.
Andrews–Askey–Roy, *Special Functions*, §3.11, pp. 166–172
(synopsis AAR-3.10–3.12). -/
theorem sum_eq_zero_of_tendsto_telescoping_certificate
    {K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    (r : ℕ) (P : ℕ → Fin (r + 1) → K) (F G : ℕ → ℤ → E) (S : ℕ → E)
    (hcert : ∀ (n : ℕ) (k : ℤ),
      ∑ j : Fin (r + 1), P n j • F (n + j.val) k = G n (k + 1) - G n k)
    (hF : ∀ n, Tendsto
      (fun N : ℕ => ∑ k ∈ Icc (-(N : ℤ)) N, F n k) atTop (nhds (S n)))
    (hboundary : ∀ n, Tendsto
      (fun N : ℕ => G n ((N : ℤ) + 1) - G n (-(N : ℤ))) atTop (nhds 0)) (n : ℕ) :
    ∑ j : Fin (r + 1), P n j • S (n + j.val) = 0 := by
  have hc : Continuous (fun v : Fin (r + 1) → E => ∑ j, P n j • v j) := by fun_prop
  have ht : Tendsto
      (fun N : ℕ => ∑ j : Fin (r + 1),
        P n j • ∑ k ∈ Icc (-(N : ℤ)) N, F (n + j.val) k) atTop
      (nhds (∑ j : Fin (r + 1), P n j • S (n + j.val))) :=
    (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hF (n + j.val))
  have he (N : ℕ) : (∑ j : Fin (r + 1),
      P n j • ∑ k ∈ Icc (-(N : ℤ)) N, F (n + j.val) k) =
        G n ((N : ℤ) + 1) - G n (-(N : ℤ)) := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [hcert]
    rw [sum_Icc_eq_sum_Ico_add _ (by omega)]
    have hs := sum_Ico_int_sub N (G n)
    have hs' := congrArg Neg.neg hs
    simp only [Finset.sum_sub_distrib, neg_sub] at hs' ⊢
    rw [hs']
    abel
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) (hboundary n)

end Finset
