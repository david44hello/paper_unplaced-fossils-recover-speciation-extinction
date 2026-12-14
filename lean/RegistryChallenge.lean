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

/-! # Count-Free 8-Moment Identifiability, Zero-Truncated 24-Moment Identifiability, Fixed-n Complex Pole Structure, and Complete Constant-Ratio Swap Classification for Unplaced Fossil Archives

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for Sections 4–5
(Theorem 2, Eq. (4.1); Theorem 3(a); Theorem 4(a), Eqs. (5.1)–(5.2); and
Theorem 4(c)) of *Unplaced Fossils Recover Ancient Speciation and Extinction
Without Family Trees*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes four coupled pure-Mathlib theorems:

1. **Count-free 5-exponential MGF and global 0–8 moment identifiability with
   zero genericity exceptions (Section 4.1, Theorem 2, Eq. (4.1)):**
   For `D_t(s) = 1 + q - q e^{ψ s}` and
   `M(s) = (1 - B) e^{φ s} / [D_t(s) (D_t(s) - B e^{φ s})]`:
   - the geometric–Negative-Binomial infinite series sums (`HasSum`) to `M(s)`
     and `M(s)⁻¹` equals the exact 5-exponential polynomial of Eq. (4.1);
   - for all `φ₁, ψ₁, q₁, φ₂, ψ₂, q₂ > 0` and `B₁, B₂ ∈ (0, 1)`, equality of
     the intensity moments `iteratedDeriv k M 0` for `0 ≤ k ≤ 8` uniquely
     identifies `(φ, ψ, q, B)` across all parameter regimes (`φ > ψ` including
     `φ = 2 ψ` and the zero-constant degeneracy `q² = B (1 + q)`, `ψ > φ`, and
     `φ = ψ`) with zero genericity exceptions.

2. **Zero-truncated 24-moment identifiability with unknown ascertainment
   (Section 4.2, Theorem 3(a)):**
   For all `φ₁, ψ₁, q₁, φ₂, ψ₂, q₂ > 0`, `B₁, B₂ ∈ (0, 1)`, and unknown
   ascertainment probabilities `a₁, a₂ ∈ (0, 1]`, equality of the first `24`
   positive-order zero-truncated moments `iteratedDeriv k M 0 / a`
   (`1 ≤ k ≤ 24`) uniquely identifies all five parameters `(φ, ψ, q, B, a)`.

3. **Fixed-`n` conditional MGF, minimal support limit, and order-`(n + 1)`
   complex pole structure (Section 5, Theorem 4(a), Eqs. (5.1)–(5.2)):**
   For every integer `n ≥ 1`, `φ, ψ, q > 0`, and `X ∈ (0, 1)`:
   - the finite binomial–Negative-Binomial sum equals the closed-form MGF
     `M_n(s) = e^{φ s} [(1 - X) D_t(s) + X e^{φ s}]^{n - 1} / D_t(s)^{n + 1}`
     of Eq. (5.1);
   - the minimal support limit `s⁻¹ log M_n(s) → φ` as `s → -∞` uniquely
     determines `φ`;
   - over `ℂ`, the zeros of `D_t(s)` are precisely
     `s_k = (log(1 + 1/q) + 2 π i k) / ψ` (`k ∈ ℤ`, Eq. (5.2)); at every such
     zero, the complex numerator evaluates to `X^{n - 1} e^{n φ s} ≠ 0` (no
     pole–zero cancellation) and `D_t` has nonzero simple derivative
     `-ψ (1 + q) ≠ 0`, making `s_k` uncancelled poles of exact order `n + 1`
     whose spacing `2 π / ψ` and real part `log(1 + 1/q) / ψ` uniquely
     determine `(ψ, q)`.

4. **Complete constant-ratio swap classification at complete living sampling
   `ρ = 1` (Section 5, Theorem 4(c)):**
   - **Forward rigidity:** if positive rates `(λ, μ)` and survival functions
     `p, p* ∈ (0, 1)` on `(0, R)` satisfy the backward Riccati ODEs
     `p' = p (λ (1 - p) - μ)` and `(p*)' = p* (μ (1 - p*) - λ)` together with
     equal hidden-daughter birth rate `λ (1 - p) = μ (1 - p*)` on `(0, R)`,
     then `λ / μ` is strictly constant on `(0, R)`.
   - **Converse invariance:** if `λ = c μ` (`c > 0`) on `[0, R]` with
     `p(0) = 1` and `H(0) = H*(0) = 0`, then `p*(t) = 1 - c (1 - p(t))`
     satisfies `p*(0) = 1`, solves the swapped Riccati ODE with
     `μ (1 - p*) = λ (1 - p)` and `H* = H / c` on `[0, R]`, and (for `H(R) > 0`)
     yields `C* = C / c` while preserving both the normalized tail `X` and the
     hidden mean parameter `q` identically.

The underlying continuous-time birth–death–fossil branching-process
construction (Section 2, Lemma 2.2), order-1 congruence families and
separated-pair inversion (Section 3, Theorem 1), four-category zero-truncated
tail recurrence and sparse-safe second differences (Section 4.2,
Theorem 3(b)–(c)), fixed-`n` one-parameter `C`-family sampling dichotomy
(Section 5, Theorem 4(b)), nonparametric minimax risk bounds (Sections 6–7,
Theorems 5–7), and numerical/empirical diagnostics (Section 8) remain outside
this comparison.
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
  sorry

end UnplacedFossilsTarget
