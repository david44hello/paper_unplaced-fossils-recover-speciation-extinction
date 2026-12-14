/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Core Pure-Mathlib Definitions for Unplaced Fossil Identifiability and Minimax Analysis

Shared pure-Mathlib definitions for the birth--death--fossil parameterization, moment and
covariance operators, count-free and zero-truncated moment generating functions, fixed-size
complex pole structure, finite-state generator commutator, Karlin TP₂ kernels, triangular
normalized falling-factorial operators, and binomial-thinning transitions.
-/

noncomputable section

namespace UnplacedFossils

open scoped BigOperators

/-! ### Section 2: Direct Parameterization and Conditional Branching Law -/

/-- Normalized tail function `B = C X / (1 - C + C X)`. -/
def paramB (C X : ℝ) : ℝ :=
  C * X / (1 - C + C * X)

/-- Sampled-survival probability `p = B / (B + q)`. -/
def paramP (C X q : ℝ) : ℝ :=
  paramB C X / (paramB C X + q)

/-- Pulled visible birth rate `b = C g / (1 - C + C X)`. -/
def paramPulledB (C X g : ℝ) : ℝ :=
  C * g / (1 - C + C * X)

/-- Hidden-daughter birth rate `L = q g / X`. -/
def paramL (X g q : ℝ) : ℝ :=
  q * g / X

/-- Speciation rate `λ = b + L`. -/
def paramLam (C X g q : ℝ) : ℝ :=
  paramPulledB C X g + paramL X g q

/-- Extinction-times-speciation product `μ λ = q' g / X + q (1 + q) g² / X²`. -/
def paramMuLam (X g q q' : ℝ) : ℝ :=
  q' * g / X + q * (1 + q) * g ^ 2 / X ^ 2

/-- Extinction rate `μ = (μ λ) / λ`. -/
def paramMu (C X g q q' : ℝ) : ℝ :=
  paramMuLam X g q q' / paramLam C X g q

/-- Living sampling probability `ρ = C / (C + q(0))`. -/
def paramRho (C q0 : ℝ) : ℝ :=
  C / (C + q0)

/-- Geometric extant-richness probability `P(N = n | N > 0) = (1 - C) C^(n - 1)` for `n ≥ 1`. -/
def geomWeight (C : ℝ) (n : ℕ) : ℝ :=
  (1 - C) * C ^ (n - 1)

/-- Negative Binomial weight `C(v + h, h) q^h / (1 + q)^(v + h + 1)`. -/
def nbWeight (q : ℝ) (v h : ℕ) : ℝ :=
  (Nat.choose (v + h) h : ℝ) * q ^ h / (1 + q) ^ (v + h + 1)

/-- Hidden-rate product `w = ψ q`. -/
def hiddenProd (ψ q : ℝ) : ℝ := ψ * q

/-- Single-survivor first-moment intensity `O = φ + 2 w`. -/
def meanO (φ ψ q : ℝ) : ℝ := φ + 2 * hiddenProd ψ q

/-- Visible-plus-hidden slope factor `G = φ + w`. -/
def meanG (φ ψ q : ℝ) : ℝ := φ + hiddenProd ψ q

/-- Per-extra-survivor first-moment increment `P = X (φ + w)`. -/
def meanP (φ ψ q X : ℝ) : ℝ := X * meanG φ ψ q

/-- Conditional first-moment intensity `m_n = O + (n - 1) P`. -/
def meanMn (φ ψ q X : ℝ) (n : ℕ) : ℝ :=
  meanO φ ψ q + ((n : ℝ) - 1) * meanP φ ψ q X

/-! ### Section 3: Cross-Time Covariance and Separated-Pair Inversion -/

/-- `T = w / X`. -/
def covT (ψ q X : ℝ) : ℝ := hiddenProd ψ q / X

/-- `A = X (ψ + w)`. -/
def covA (ψ q X : ℝ) : ℝ := X * (ψ + hiddenProd ψ q)

/-- Local half-variance `b₀ = A T = ψ² q (1 + q)`. -/
def localB0 (ψ q : ℝ) : ℝ := ψ ^ 2 * q * (1 + q)

/-- Single-survivor off-diagonal covariance density `K₁(s, t) = 2 A(s) T(t)`. -/
def covK1 (ψs qs Xs ψt qt Xt : ℝ) : ℝ :=
  2 * covA ψs qs Xs * covT ψt qt Xt

/-- Affine covariance increment `Δ(s, t) = P(s)(O(t) - P(t)) + X(s)² (ψ(s) - φ(s)) T(t)`. -/
def covDelta (φs ψs qs Xs φt ψt qt Xt : ℝ) : ℝ :=
  meanP φs ψs qs Xs * (meanO φt ψt qt - meanP φt ψt qt Xt) +
    Xs ^ 2 * (ψs - φs) * covT ψt qt Xt

/-- Conditional cross-time covariance `K_n(s, t) = K₁(s, t) + (n - 1) Δ(s, t)`. -/
def covKn (φs ψs qs Xs φt ψt qt Xt : ℝ) (n : ℕ) : ℝ :=
  covK1 ψs qs Xs ψt qt Xt + ((n : ℝ) - 1) * covDelta φs ψs qs Xs φt ψt qt Xt

/-! ### Sections 4–5: Count-Free, Zero-Truncated, and Fixed-n Moment Generating Functions -/

/-- Real MGF denominator `D_t(s) = 1 + q - q e^(ψ s)`. -/
def mgfDenom (ψ q s : ℝ) : ℝ :=
  1 + q - q * Real.exp (ψ * s)

/-- Complex MGF denominator `D_t(s) = 1 + q - q e^(ψ s)` on `ℂ`. -/
def mgfDenomC (ψ q : ℝ) (s : ℂ) : ℂ :=
  (1 + (q : ℂ)) - (q : ℂ) * Complex.exp ((ψ : ℂ) * s)

/-- Count-free survival-conditioned intensity MGF `M(s) = (1 - B) e^(φ s) / [D_t(s)(D_t(s) - B e^(φ s))]`. -/
def countFreeMGF (φ ψ q B s : ℝ) : ℝ :=
  (1 - B) * Real.exp (φ * s) /
    (mgfDenom ψ q s * (mgfDenom ψ q s - B * Real.exp (φ * s)))

/-- Five-exponential reciprocal `1 / M(s)` in Theorem 2. -/
def countFreeRecip (φ ψ q B s : ℝ) : ℝ :=
  ((1 + q) ^ 2 * Real.exp (-φ * s)
    - 2 * q * (1 + q) * Real.exp ((ψ - φ) * s)
    + q ^ 2 * Real.exp ((2 * ψ - φ) * s)
    - B * (1 + q)
    + B * q * Real.exp (ψ * s)) / (1 - B)

/-- Fixed-`n` intensity MGF `M_n(s) = e^(φ s) [(1 - X) D_t(s) + X e^(φ s)]^(n - 1) / D_t(s)^(n + 1)`. -/
def fixedNMGF (φ ψ q X : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (φ * s) * ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)) ^ (n - 1) /
    (mgfDenom ψ q s) ^ (n + 1)

/-- Complex numerator of `M_n(s)`: `e^(φ s) [(1 - X) D_t(s) + X e^(φ s)]^(n - 1)`. -/
def fixedNMGFNumC (φ ψ q X : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((φ : ℂ) * s) *
    ((1 - (X : ℂ)) * mgfDenomC ψ q s + (X : ℂ) * Complex.exp ((φ : ℂ) * s)) ^ (n - 1)

/-- Zero-truncated ascertainment probability `a = 1 - (1 - C) u / (1 - C η)`. -/
def ztAscertainment (C u η : ℝ) : ℝ :=
  1 - (1 - C) * u / (1 - C * η)

/-- Zero-truncated observed richness tail `S_j = A₀ C^j - B₀ (C η)^j`. -/
def ztTail (C u η : ℝ) (j : ℕ) : ℝ :=
  (1 / ztAscertainment C u η) * C ^ j -
    ((1 / ztAscertainment C u η) - 1) * (C * η) ^ j

/-! ### Sections 6–7: Generator Commutator, Karlin TP₂, Falling-Factorial ODE, and Binomial Thinning -/

/-- Truncated linear birth--death generator matrix `Q` on `Fin (M + 1)`. -/
def bdGenMat (M : ℕ) (lam0 mu0 : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun i j =>
    if j.val = i.val + 1 then lam0 * (i.val : ℝ)
    else if i.val = j.val + 1 then mu0 * (i.val : ℝ)
    else if i = j then -(lam0 + mu0) * (i.val : ℝ)
    else 0

/-- Diagonal linear recording matrix `D_{k,k} = γ k` on `Fin (M + 1)`. -/
def recDiagMat (M : ℕ) (γ : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.diagonal (fun i : Fin (M + 1) => γ * (i.val : ℝ))

/-- Total positivity of order 2 (`TP₂`) for a finite matrix. -/
def IsTP2 {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧
  (∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → P i₁ j₁ * P i₂ j₂ ≥ P i₁ j₂ * P i₂ j₁)

/-- Falling factorial `(h)_j = ∏_{i < j} (h - i)` on `ℝ`. -/
def fallingFact (h : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (h - (i : ℝ))

/-- Normalized falling-factorial observable `R_j(q, h) = (h)_j / q^j`. -/
def normFallingFact (q h : ℝ) (j : ℕ) : ℝ :=
  fallingFact h j / q ^ j

/-- Birth--death-with-immigration generator applied to a function of `h : ℝ`. -/
def bdiGenApply (L D V : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (h + 2 * V) * L * (f (h + 1) - f h) + h * D * (f (h - 1) - f h)

/-- Binomial-thinning operator `B_j(f, p) = ∑_{i=0}^j C(j, i) p^i (1 - p)^(j - i) f(i)`. -/
def binomThin (f : ℕ → ℝ) (j : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℝ) * p ^ i * (1 - p) ^ (j - i) * f i

/-- Single-line mark-multiplication operator `f_j ↦ (φ₀ + j ψ₀) f_j + (j + 2) w₀ f_{j + 1}`. -/
def markMultOp (φ0 ψ0 w0 : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (φ0 + (j : ℝ) * ψ0) * f j + ((j : ℝ) + 2) * w0 * f (j + 1)

end UnplacedFossils
