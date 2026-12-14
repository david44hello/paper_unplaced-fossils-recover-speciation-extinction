-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import UnplacedFossils.Proofs.CountFreeAndZeroTruncated
import UnplacedFossils.Proofs.FixedNAndSwap

/-! # Proof of the Standalone `UnplacedFossilsTarget` Comparison Theorem

Proves `UnplacedFossilsTarget.unplaced_fossils_moment_identifiability_poles_and_swap`
with zero open proofs and zero custom axioms by privately importing the
unconditional `UnplacedFossils` proof modules (`CountFreeAndZeroTruncated` and
`FixedNAndSwap`, backed by `Defs.Core`).
-/

@[expose] public section

namespace UnplacedFossilsTarget

open scoped BigOperators

/-- Unified zero-custom-definition theorem: count-free 5-exponential MGF and
global 0–8 moment identifiability with zero genericity exceptions (Theorem 2,
Eq. (4.1)), zero-truncated 24-moment identifiability with unknown ascertainment
(Theorem 3(a)), fixed-`n` binomial–Negative-Binomial MGF, minimal support limit
`φ`, and order-`(n + 1)` complex pole structure (Theorem 4(a), Eqs. (5.1)–(5.2)),
and complete constant-ratio swap classification at `ρ = 1` (Theorem 4(c)). -/
theorem unplaced_fossils_moment_identifiability_poles_and_swap :
    let mgfDenom : ℝ → ℝ → ℝ → ℝ := fun ψ q s =>
      1 + q - q * Real.exp (ψ * s)
    let mgfDenomC : ℝ → ℝ → ℂ → ℂ := fun ψ q s =>
      (1 + (q : ℂ)) - (q : ℂ) * Complex.exp ((ψ : ℂ) * s)
    let countFreeMGF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun φ ψ q B s =>
      (1 - B) * Real.exp (φ * s) /
        (mgfDenom ψ q s * (mgfDenom ψ q s - B * Real.exp (φ * s)))
    let countFreeRecip : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun φ ψ q B s =>
      ((1 + q) ^ 2 * Real.exp (-φ * s)
        - 2 * q * (1 + q) * Real.exp ((ψ - φ) * s)
        + q ^ 2 * Real.exp ((2 * ψ - φ) * s)
        - B * (1 + q)
        + B * q * Real.exp (ψ * s)) / (1 - B)
    let fixedNMGF : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℝ := fun φ ψ q X n s =>
      Real.exp (φ * s) * ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)) ^ (n - 1) /
        (mgfDenom ψ q s) ^ (n + 1)
    let fixedNMGFNumC : ℝ → ℝ → ℝ → ℝ → ℕ → ℂ → ℂ := fun φ ψ q X n s =>
      Complex.exp ((φ : ℂ) * s) *
        ((1 - (X : ℂ)) * mgfDenomC ψ q s + (X : ℂ) * Complex.exp ((φ : ℂ) * s)) ^ (n - 1)
    -- Part 1: Count-Free 5-Exponential MGF & Global 0–8 Moment Identifiability (Theorem 2, Eq. (4.1))
    ((∀ (φ ψ q B s : ℝ), 0 < φ → 0 < ψ → 0 < q → 0 < B → B < 1 →
        q * Real.exp (ψ * s) < 1 + q →
        B * Real.exp (φ * s) < mgfDenom ψ q s →
        HasSum (fun v : ℕ =>
          (1 - B) * B ^ v * Real.exp (((v + 1 : ℕ) : ℝ) * φ * s) /
            (mgfDenom ψ q s) ^ (v + 2)) (countFreeMGF φ ψ q B s) ∧
        (countFreeMGF φ ψ q B s)⁻¹ = countFreeRecip φ ψ q B s) ∧
      (∀ (φ1 ψ1 q1 B1 φ2 ψ2 q2 B2 : ℝ),
        0 < φ1 → 0 < ψ1 → 0 < q1 → 0 < B1 → B1 < 1 →
        0 < φ2 → 0 < ψ2 → 0 < q2 → 0 < B2 → B2 < 1 →
        (∀ k ≤ 8,
          iteratedDeriv k (countFreeMGF φ1 ψ1 q1 B1) 0 =
          iteratedDeriv k (countFreeMGF φ2 ψ2 q2 B2) 0) →
        φ1 = φ2 ∧ ψ1 = ψ2 ∧ q1 = q2 ∧ B1 = B2)) ∧
    -- Part 2: Zero-Truncated 24-Moment Identifiability With Unknown Ascertainment (Theorem 3(a))
    (∀ (φ1 ψ1 q1 B1 a1 φ2 ψ2 q2 B2 a2 : ℝ),
      0 < φ1 → 0 < ψ1 → 0 < q1 → 0 < B1 → B1 < 1 → 0 < a1 → a1 ≤ 1 →
      0 < φ2 → 0 < ψ2 → 0 < q2 → 0 < B2 → B2 < 1 → 0 < a2 → a2 ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 24 →
        iteratedDeriv k (countFreeMGF φ1 ψ1 q1 B1) 0 / a1 =
        iteratedDeriv k (countFreeMGF φ2 ψ2 q2 B2) 0 / a2) →
      φ1 = φ2 ∧ ψ1 = ψ2 ∧ q1 = q2 ∧ B1 = B2 ∧ a1 = a2) ∧
    -- Part 3: Fixed-n MGF, Minimal Support Limit, and Order-(n + 1) Complex Poles (Theorem 4(a), Eqs. (5.1)–(5.2))
    ((∀ (φ ψ q X s : ℝ) (n : ℕ), 1 ≤ n → mgfDenom ψ q s ≠ 0 →
        (∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℝ) * X ^ k * (1 - X) ^ (n - 1 - k) *
            Real.exp (((k + 1 : ℕ) : ℝ) * φ * s) / (mgfDenom ψ q s) ^ (k + 2)) =
        fixedNMGF φ ψ q X n s) ∧
      (∀ (φ ψ q X : ℝ) (n : ℕ),
        1 ≤ n → 0 < φ → 0 < ψ → 0 < q → 0 < X → X < 1 →
        Filter.Tendsto (fun s : ℝ => s⁻¹ * Real.log (fixedNMGF φ ψ q X n s))
          Filter.atBot (nhds φ)) ∧
      (∀ (φ ψ q X : ℝ) (n : ℕ) (s : ℂ),
        1 ≤ n → 0 < φ → 0 < ψ → 0 < q → 0 < X → X < 1 →
        (mgfDenomC ψ q s = 0 ↔
          ∃ k : ℤ,
            s = ((Real.log (1 + 1 / q) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (ψ : ℂ)) ∧
        (mgfDenomC ψ q s = 0 →
          fixedNMGFNumC φ ψ q X n s =
            (X : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * (φ : ℂ) * s) ∧
          fixedNMGFNumC φ ψ q X n s ≠ 0 ∧
          HasDerivAt (mgfDenomC ψ q) (-((ψ : ℂ) * (1 + (q : ℂ)))) s ∧
          -((ψ : ℂ) * (1 + (q : ℂ))) ≠ 0)) ∧
      (∀ (ψ1 q1 ψ2 q2 : ℝ), 0 < ψ1 → 0 < q1 → 0 < ψ2 → 0 < q2 →
        2 * Real.pi / ψ1 = 2 * Real.pi / ψ2 →
        Real.log (1 + 1 / q1) / ψ1 = Real.log (1 + 1 / q2) / ψ2 →
        ψ1 = ψ2 ∧ q1 = q2)) ∧
    -- Part 4: Complete Constant-Ratio Swap Classification at Complete Sampling ρ = 1 (Theorem 4(c))
    ((∀ (R : ℝ) (lam mu p pStar : ℝ → ℝ), 0 < R →
        (∀ t ∈ Set.Ioo 0 R,
          0 < lam t ∧ 0 < mu t ∧ 0 < p t ∧ p t < 1 ∧ 0 < pStar t ∧ pStar t < 1 ∧
          HasDerivAt p (p t * (lam t * (1 - p t) - mu t)) t ∧
          HasDerivAt pStar (pStar t * (mu t * (1 - pStar t) - lam t)) t ∧
          lam t * (1 - p t) = mu t * (1 - pStar t)) →
        ∀ t₁ ∈ Set.Ioo 0 R, ∀ t₂ ∈ Set.Ioo 0 R, lam t₁ / mu t₁ = lam t₂ / mu t₂) ∧
      (∀ (R c : ℝ) (lam mu p H HStar : ℝ → ℝ), 0 < R → 0 < c →
        p 0 = 1 → H 0 = 0 → HStar 0 = 0 →
        let pStar : ℝ → ℝ := fun t => 1 - c * (1 - p t)
        (∀ t ∈ Set.Icc 0 R,
          lam t = c * mu t ∧ 0 < mu t ∧ 0 < p t ∧ 0 < pStar t ∧
          H t < 1 ∧ HStar t < 1 ∧
          HasDerivAt p ((lam t - mu t) * p t - lam t * (p t) ^ 2) t ∧
          HasDerivAt H (lam t * p t * (1 - H t)) t ∧
          HasDerivAt HStar (mu t * pStar t * (1 - HStar t)) t) →
        pStar 0 = 1 ∧
        (∀ t ∈ Set.Icc 0 R,
          HasDerivAt pStar ((mu t - lam t) * pStar t - mu t * (pStar t) ^ 2) t ∧
          mu t * (1 - pStar t) = lam t * (1 - p t) ∧
          HStar t = H t / c) ∧
        (0 < H R →
          HStar R = H R / c ∧
          (∀ t ∈ Set.Icc 0 R, (HStar R - HStar t) / HStar R = (H R - H t) / H R) ∧
          (∀ t ∈ Set.Icc 0 R,
            mu t * (1 - pStar t) * (HStar R - HStar t) / (mu t * pStar t * (1 - HStar t)) =
            lam t * (1 - p t) * (H R - H t) / (lam t * p t * (1 - H t)))))) := by
  exact ⟨⟨UnplacedFossils.thm_2_countfree_mgf_and_identifiability_proved.1,
      UnplacedFossils.thm_2_countfree_mgf_and_identifiability_proved.2.1⟩,
    UnplacedFossils.thm_3_a_zero_truncated_24moment_identifiability_proved.1,
    ⟨UnplacedFossils.thm_4_a_fixed_n_mgf_and_support_limit_proved.1,
     UnplacedFossils.thm_4_a_fixed_n_mgf_and_support_limit_proved.2,
     UnplacedFossils.thm_4_a_complex_poles_and_parameter_recovery_proved.1,
     UnplacedFossils.thm_4_a_complex_poles_and_parameter_recovery_proved.2.1⟩,
    UnplacedFossils.thm_4_c_constant_ratio_swap_iff_proved⟩

end UnplacedFossilsTarget
