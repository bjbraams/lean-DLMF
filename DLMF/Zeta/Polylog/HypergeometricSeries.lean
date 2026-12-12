/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Basic.Polylog
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.Zeta.Basic.PolylogProperties
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties

/-!
# Polylogarithms as generalized hypergeometric series

Andrews, Askey and Roy, *Special Functions*, §2.6, pp. 102–107. Canonical continued
polylogarithms agree with their hypergeometric power series on the complete complex unit disk.

## Main results

* `polylog_natCast_eq_generalizedHypergeometric`: `Li_n(z)` as a generalized hypergeometric
  series on the unit disk.
-/

public section

namespace DLMF.Zeta

/-- A nonnegative integer-order polylogarithm is a generalized hypergeometric series
on the complex unit disk. Andrews–Askey–Roy, *Special Functions*, §2.6,
pp. 102–107. At order two this is the `3F2`
dilogarithm representation; order zero is included. -/
theorem polylog_natCast_eq_generalizedHypergeometric {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    polylog (n : ℂ) z = z *
      DLMF.Hypergeometric.generalizedHypergeometric
        (Multiset.replicate (n + 1) (1 : ℂ)) (Multiset.replicate n (2 : ℂ)) z := by
  let a := Multiset.replicate (n + 1) (1 : ℂ)
  let b := Multiset.replicate n (2 : ℂ)
  have hb : DLMF.Hypergeometric.LowerParametersRegular b := by
    intro t ht m hm
    have ht' : t = 2 := (Multiset.mem_replicate.mp ht).2
    rw [ht'] at hm
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := DLMF.Hypergeometric.hasSum_generalizedHypergeometric_of_norm_lt_one
    (a := a) (b := b) (by simp [a, b]) hb hz
  refine (hasSum_polylog hz).unique ((hs.mul_left z).congr_fun fun k => ?_)
  have h2 : (ascPochhammer ℂ k).eval 2 = ((k + 1).factorial : ℂ) := by
    have h := factorial_mul_ascPochhammer ℂ 1 k
    norm_num at h
    simpa only [Nat.add_comm 1 k] using h
  simp only [Complex.cpow_natCast, DLMF.Hypergeometric.generalizedHypergeometricCoeff,
    DLMF.Hypergeometric.pochhammerProduct, a, b, Multiset.map_replicate, Multiset.prod_replicate,
    DLMF.Hypergeometric.pochhammer, ascPochhammer_eval_one, h2, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

end DLMF.Zeta
