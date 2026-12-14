/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import UnplacedFossils.Defs.Core
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

public section

/-!
# Count-Free and Zero-Truncated Fossil Archive Identifiability

Complete unconditional pure-Mathlib proofs of Theorems 2 and 3(a)–(c) (plus the Vandermonde
exponential-polynomial engine and the zero-truncation edge-product / `h(t)` ODE lemma) from
*Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees*:
- Vandermonde uniqueness for exponential polynomials and Leibniz equivalence of `M` and `M⁻¹`
  derivatives at `0`,
- Count-free 5-exponential MGF closed form and global 0–8 moment identifiability across all
  parameter regimes with zero genericity exceptions,
- Zero-truncated 24-moment identifiability via 25-term Vandermonde independence and minimal-exponent
  asymptotics, plus the polynomial vanishing lemma for `F ≥ k` truncation,
- Four-category two-exponential tail recurrence, negative Hankel determinant, unique root recovery,
  and raw-vs-centered unbiasing identity,
- Sparse-safe second-difference ascertainment law (separated intervals and full-horizon falling
  factorial),
- Visible-tree edge-product cancellation and `h(t) = 1 - ζ(t) / (1 - p(t))` ODE equivalence.
-/

namespace UnplacedFossils

open scoped BigOperators Matrix

/-! ### Private Helpers: Iterated Derivatives of Exponential Sums and `Finsupp` Exponential Polynomials -/

private lemma iteratedDeriv_finset_sum_exp {ι : Type*} (S : Finset ι) (α c : ι → ℝ) :
    ∀ (k : ℕ) (s : ℝ),
      iteratedDeriv k (fun t => ∑ i ∈ S, c i * Real.exp (α i * t)) s =
        ∑ i ∈ S, c i * (α i) ^ k * Real.exp (α i * s)
  | 0, s => by simp [iteratedDeriv_zero]
  | k + 1, s => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => ∑ i ∈ S, c i * Real.exp (α i * t)) =
        fun t => ∑ i ∈ S, c i * (α i) ^ k * Real.exp (α i * t) :=
      funext (iteratedDeriv_finset_sum_exp S α c k)
    rw [hfun]
    have hderiv : HasDerivAt (fun t => ∑ i ∈ S, c i * (α i) ^ k * Real.exp (α i * t))
        (∑ i ∈ S, c i * (α i) ^ (k + 1) * Real.exp (α i * s)) s := by
      have hterm : ∀ i ∈ S, HasDerivAt (fun t => c i * (α i) ^ k * Real.exp (α i * t))
          (c i * (α i) ^ (k + 1) * Real.exp (α i * s)) s := by
        intro i _
        have h1 : HasDerivAt (fun t => α i * t) (α i) s := by
          simpa using (hasDerivAt_id s).const_mul (α i)
        have h2 := h1.exp.const_mul (c i * (α i) ^ k)
        convert h2 using 1
        ring
      exact HasDerivAt.fun_sum hterm
    exact hderiv.deriv

private lemma iteratedDeriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[nhds x] g) : ∀ k : ℕ, iteratedDeriv k f x = iteratedDeriv k g x
  | 0 => by simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : iteratedDeriv k f =ᶠ[nhds x] iteratedDeriv k g := by
      filter_upwards [h.eventually_nhds] with y hy
      exact iteratedDeriv_eq_of_eventuallyEq hy k
    exact h1.deriv_eq

/-- **Vandermonde Exponential-Polynomial Uniqueness & Reciprocal-MGF Derivative Equivalence (Theorems 2 & 3(a) Engine):**
(1) `n` distinct real exponents whose exponential sum vanishes to order `n - 1` at `0` have all
coefficients `0`; (2) if `M₁, M₂` are smooth near `0` with `M₁(0) = M₂(0) = 1` and matching
derivatives through order `N`, then `1 / M₁` and `1 / M₂` have matching derivatives through order `N`. -/
theorem lem_4_1_exponential_vandermonde_uniqueness_proved :
    (∀ {n : ℕ} (α c : Fin n → ℝ), Function.Injective α →
      (∀ k : Fin n, ∑ i : Fin n, c i * (α i) ^ k.val = 0) →
      ∀ i : Fin n, c i = 0) ∧
    (∀ {n : ℕ} (α c : Fin n → ℝ) (k : ℕ),
      iteratedDeriv k (fun s => ∑ i : Fin n, c i * Real.exp (α i * s)) 0 =
        ∑ i : Fin n, c i * (α i) ^ k) ∧
    (∀ (M1 M2 : ℝ → ℝ) (N : ℕ),
      ContDiffAt ℝ N M1 0 → ContDiffAt ℝ N M2 0 →
      M1 0 = 1 → M2 0 = 1 →
      (∀ k ≤ N, iteratedDeriv k M1 0 = iteratedDeriv k M2 0) →
      ∀ k ≤ N, iteratedDeriv k (fun s => (M1 s)⁻¹) 0 = iteratedDeriv k (fun s => (M2 s)⁻¹) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n α c hinj hsum
    let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde α
    have hdetV : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (fun h => hij (hinj h.symm))
    have hdetVT : Vᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdetV
    have hmulVec : Vᵀ.mulVec c = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
        Pi.zero_apply]
      have hk := hsum k
      simpa [mul_comm] using hk
    have hinv : Vᵀ⁻¹ * Vᵀ = 1 := Matrix.nonsing_inv_mul Vᵀ (isUnit_iff_ne_zero.mpr hdetVT)
    have hc0 : c = 0 := by
      rw [← Matrix.one_mulVec c, ← hinv, ← Matrix.mulVec_mulVec, hmulVec, Matrix.mulVec_zero]
    intro i
    exact congrFun hc0 i
  · intro n α c k
    have h := iteratedDeriv_finset_sum_exp (Finset.univ : Finset (Fin n)) α c k 0
    simpa using h
  · intro M1 M2 N hM1 hM2 hM10 hM20 hderivs
    let A1 : ℝ → ℝ := fun s => (M1 s)⁻¹
    let A2 : ℝ → ℝ := fun s => (M2 s)⁻¹
    have hA1 : ContDiffAt ℝ N A1 0 := hM1.inv (by linarith)
    have hA2 : ContDiffAt ℝ N A2 0 := hM2.inv (by linarith)
    have hprod1 : (fun s => M1 s * A1 s) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      have hne : ∀ᶠ s in nhds (0 : ℝ), M1 s ≠ 0 :=
        hM1.continuousAt.eventually_ne (by linarith)
      filter_upwards [hne] with s hs
      exact mul_inv_cancel₀ hs
    have hprod2 : (fun s => M2 s * A2 s) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      have hne : ∀ᶠ s in nhds (0 : ℝ), M2 s ≠ 0 :=
        hM2.continuousAt.eventually_ne (by linarith)
      filter_upwards [hne] with s hs
      exact mul_inv_cancel₀ hs
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkN
      cases k with
      | zero =>
        simp [iteratedDeriv_zero, hM10, hM20]
      | succ m =>
        have hm1 : iteratedDeriv (m + 1) (fun s => M1 s * A1 s) 0 =
            iteratedDeriv (m + 1) (fun s => M2 s * A2 s) 0 := by
          rw [iteratedDeriv_eq_of_eventuallyEq hprod1 (m + 1),
            iteratedDeriv_eq_of_eventuallyEq hprod2 (m + 1)]
        have hleib1 := iteratedDeriv_mul (hM1.of_le (by exact_mod_cast hkN))
          (hA1.of_le (by exact_mod_cast hkN))
        have hleib2 := iteratedDeriv_mul (hM2.of_le (by exact_mod_cast hkN))
          (hA2.of_le (by exact_mod_cast hkN))
        change iteratedDeriv (m + 1) (M1 * A1) 0 = iteratedDeriv (m + 1) (M2 * A2) 0 at hm1
        rw [hleib1, hleib2] at hm1
        conv_lhs at hm1 => rw [Finset.sum_range_succ']
        conv_rhs at hm1 => rw [Finset.sum_range_succ']
        have htail :
            (∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) M1 0 *
                iteratedDeriv (m + 1 - (j + 1)) A1 0) =
            (∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) M2 0 *
                iteratedDeriv (m + 1 - (j + 1)) A2 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          have h1 : iteratedDeriv (j + 1) M1 0 = iteratedDeriv (j + 1) M2 0 :=
            hderivs (j + 1) (by omega)
          have h2 : iteratedDeriv (m + 1 - (j + 1)) A1 0 =
              iteratedDeriv (m + 1 - (j + 1)) A2 0 :=
            ih (m + 1 - (j + 1)) (by omega) (by omega)
          rw [h1, h2]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          iteratedDeriv_zero, hM10, hM20] at hm1
        change iteratedDeriv (m + 1) A1 0 = iteratedDeriv (m + 1) A2 0
        linarith

/-! ### Private `Finsupp ℝ ℝ` Exponential Polynomial Algebra for Theorems 2 & 3(a) -/

private noncomputable def evalExpPoly (P : ℝ →₀ ℝ) (s : ℝ) : ℝ :=
  P.sum (fun α c => c * Real.exp (α * s))

private lemma evalExpPoly_zero (s : ℝ) : evalExpPoly 0 s = 0 := by
  simp [evalExpPoly]

private lemma evalExpPoly_single (α c s : ℝ) :
    evalExpPoly (Finsupp.single α c) s = c * Real.exp (α * s) := by
  unfold evalExpPoly
  rw [Finsupp.sum_single_index (by simp)]

private lemma evalExpPoly_add (P Q : ℝ →₀ ℝ) (s : ℝ) :
    evalExpPoly (P + Q) s = evalExpPoly P s + evalExpPoly Q s := by
  unfold evalExpPoly
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

private lemma evalExpPoly_sub (P Q : ℝ →₀ ℝ) (s : ℝ) :
    evalExpPoly (P - Q) s = evalExpPoly P s - evalExpPoly Q s := by
  unfold evalExpPoly
  rw [Finsupp.sum_sub_index]
  intro _ _ _; ring

private lemma evalExpPoly_smul (a : ℝ) (P : ℝ →₀ ℝ) (s : ℝ) :
    evalExpPoly (a • P) s = a * evalExpPoly P s := by
  unfold evalExpPoly
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma iteratedDeriv_evalExpPoly (P : ℝ →₀ ℝ) (k : ℕ) :
    iteratedDeriv k (evalExpPoly P) 0 = P.sum (fun α c => c * α ^ k) := by
  have hfun : evalExpPoly P = fun s => ∑ α ∈ P.support, P α * Real.exp (α * s) := by
    funext s
    rfl
  rw [hfun]
  have h := iteratedDeriv_finset_sum_exp P.support id (fun α => P α) k 0
  simpa [Finsupp.sum] using h

private lemma finsupp_eq_zero_of_iteratedDeriv_zero (P : ℝ →₀ ℝ) (N : ℕ)
    (hcard : P.support.card ≤ N)
    (hzero : ∀ k < N, iteratedDeriv k (evalExpPoly P) 0 = 0) :
    P = 0 := by
  set m := P.support.card
  let e : Fin m ≃ P.support := P.support.equivFin.symm
  let α : Fin m → ℝ := fun i => (e i).val
  let c : Fin m → ℝ := fun i => P (α i)
  have hinj : Function.Injective α := fun i j hij => e.injective (Subtype.ext hij)
  have hsum : ∀ k : Fin m, ∑ i : Fin m, c i * (α i) ^ k.val = 0 := by
    intro k
    have hk := hzero k.val (lt_of_lt_of_le k.isLt hcard)
    rw [iteratedDeriv_evalExpPoly] at hk
    have heq : (∑ i : Fin m, c i * (α i) ^ k.val) = P.sum (fun a b => b * a ^ k.val) := by
      unfold Finsupp.sum
      rw [← Finset.sum_attach P.support (fun a => P a * a ^ k.val)]
      exact Fintype.sum_equiv e (fun i => c i * (α i) ^ k.val)
        (fun a => P a.val * a.val ^ k.val) (fun _ => rfl)
    rw [heq, hk]
  have hc0 := lem_4_1_exponential_vandermonde_uniqueness_proved.1 α c hinj hsum
  ext a
  by_cases ha : a ∈ P.support
  · have := hc0 (e.symm ⟨a, ha⟩)
    simpa [c, α] using this
  · exact Finsupp.notMem_support_iff.mp ha

private noncomputable def mulExpPoly (P Q : ℝ →₀ ℝ) : ℝ →₀ ℝ :=
  P.sum (fun a ca => Q.sum (fun b cb => Finsupp.single (a + b) (ca * cb)))

private lemma evalExpPoly_mulExpPoly (P Q : ℝ →₀ ℝ) (s : ℝ) :
    evalExpPoly (mulExpPoly P Q) s = evalExpPoly P s * evalExpPoly Q s := by
  unfold mulExpPoly
  have hsum_eval : ∀ (S : Finset ℝ) (f : ℝ → (ℝ →₀ ℝ)),
      evalExpPoly (∑ i ∈ S, f i) s = ∑ i ∈ S, evalExpPoly (f i) s := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [evalExpPoly_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, evalExpPoly_add, ih, Finset.sum_insert ha]
  unfold Finsupp.sum
  dsimp only
  rw [hsum_eval]
  simp_rw [hsum_eval, evalExpPoly_single]
  unfold evalExpPoly Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_mul, Real.exp_add]
  ring

private lemma mulExpPoly_apply (P Q : ℝ →₀ ℝ) (x : ℝ) :
    (mulExpPoly P Q) x =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (Finsupp.single (a + b) (P a * Q b)) x := by
  unfold mulExpPoly Finsupp.sum
  simp [Finsupp.finsetSum_apply]

private lemma mulExpPoly_support_subset (P Q : ℝ →₀ ℝ) :
    (mulExpPoly P Q).support ⊆ P.support.image₂ (· + ·) Q.support := by
  intro x hx
  rw [Finsupp.mem_support_iff, mulExpPoly_apply] at hx
  by_contra hnot
  apply hx
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have hne : x ≠ a + b := fun h => hnot (Finset.mem_image₂.mpr ⟨a, ha, b, hb, h.symm⟩)
  exact Finsupp.single_eq_of_ne hne

private noncomputable def recipPoly (φ ψ q B : ℝ) : ℝ →₀ ℝ :=
  Finsupp.single (-φ) ((1 + q) ^ 2 / (1 - B)) +
  Finsupp.single (ψ - φ) (-2 * q * (1 + q) / (1 - B)) +
  Finsupp.single (2 * ψ - φ) (q ^ 2 / (1 - B)) +
  Finsupp.single 0 (-B * (1 + q) / (1 - B)) +
  Finsupp.single ψ (B * q / (1 - B))

private lemma evalExpPoly_recipPoly (φ ψ q B s : ℝ) :
    evalExpPoly (recipPoly φ ψ q B) s = countFreeRecip φ ψ q B s := by
  unfold recipPoly countFreeRecip
  simp only [evalExpPoly_add, evalExpPoly_single, zero_mul, Real.exp_zero, mul_one]
  ring

private lemma recipPoly_support_subset (φ ψ q B : ℝ) :
    (recipPoly φ ψ q B).support ⊆ ({-φ, ψ - φ, 2 * ψ - φ, 0, ψ} : Finset ℝ) := by
  intro x hx
  rw [Finsupp.mem_support_iff] at hx
  unfold recipPoly at hx
  simp only [Finsupp.add_apply] at hx
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h1, h2, h3, h4, h5⟩
  rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
    Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4,
    Finsupp.single_eq_of_ne h5] at hx
  simp at hx

private lemma recipPoly_apply_neg_phi {φ ψ q B : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    (recipPoly φ ψ q B) (-φ) = (1 + q) ^ 2 / (1 - B) := by
  unfold recipPoly
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  have h1 : -φ ≠ ψ - φ := by linarith
  have h2 : -φ ≠ 2 * ψ - φ := by linarith
  have h3 : -φ ≠ (0 : ℝ) := by linarith
  have h4 : -φ ≠ ψ := by linarith
  rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
    Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
  ring

private lemma recipPoly_eq_zero_of_lt_neg_phi {φ ψ q B α : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hα : α < -φ) :
    (recipPoly φ ψ q B) α = 0 := by
  by_contra hne
  have hmem := recipPoly_support_subset φ ψ q B (Finsupp.mem_support_iff.mpr hne)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> linarith

private noncomputable def recipMaxExp (φ ψ : ℝ) : ℝ :=
  if ψ < φ then ψ else if ψ = φ then φ else 2 * ψ - φ

private lemma recipPoly_apply_max_pos {φ ψ q B : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hq : 0 < q) (hB : 0 < B) (hB1 : B < 1) :
    0 < (recipPoly φ ψ q B) (recipMaxExp φ ψ) := by
  unfold recipMaxExp recipPoly
  split_ifs with hlt heq
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    have h1 : ψ ≠ -φ := by linarith
    have h2 : ψ ≠ ψ - φ := by linarith
    have h3 : ψ ≠ 2 * ψ - φ := by linarith
    have h4 : ψ ≠ (0 : ℝ) := by linarith
    rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
      Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
    have h1B : 0 < 1 - B := by linarith
    have : 0 + 0 + 0 + 0 + B * q / (1 - B) = B * q / (1 - B) := by ring
    rw [this]
    positivity
  · rcases heq with rfl
    simp only [Finsupp.add_apply]
    have h1 : ψ ≠ -ψ := by linarith
    have h2 : ψ ≠ ψ - ψ := by linarith
    have h3 : 2 * ψ - ψ = ψ := by ring
    have h4 : ψ ≠ (0 : ℝ) := by linarith
    rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h3, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h4, Finsupp.single_eq_same]
    have h1B : 0 < 1 - B := by linarith
    have : 0 + 0 + q ^ 2 / (1 - B) + 0 + B * q / (1 - B) = (q ^ 2 + B * q) / (1 - B) := by ring
    rw [this]
    positivity
  · have hgt : φ < ψ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    have h1 : 2 * ψ - φ ≠ -φ := by linarith
    have h2 : 2 * ψ - φ ≠ ψ - φ := by linarith
    have h3 : 2 * ψ - φ ≠ (0 : ℝ) := by linarith
    have h4 : 2 * ψ - φ ≠ ψ := by linarith
    rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
      Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
    have h1B : 0 < 1 - B := by linarith
    have : 0 + 0 + q ^ 2 / (1 - B) + 0 + 0 = q ^ 2 / (1 - B) := by ring
    rw [this]
    positivity

private lemma recipPoly_eq_zero_of_gt_max {φ ψ q B α : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hα : recipMaxExp φ ψ < α) :
    (recipPoly φ ψ q B) α = 0 := by
  by_contra hne
  have hmem := recipPoly_support_subset φ ψ q B (Finsupp.mem_support_iff.mpr hne)
  unfold recipMaxExp at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  split_ifs at hα with hlt heq
  · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> linarith
  · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have hgt : φ < ψ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> linarith

private lemma recipPoly_eq_iff_params {φ1 ψ1 q1 B1 φ2 ψ2 q2 B2 : ℝ}
    (hφ1 : 0 < φ1) (hψ1 : 0 < ψ1) (hq1 : 0 < q1) (hB1 : 0 < B1) (hB11 : B1 < 1)
    (hφ2 : 0 < φ2) (hψ2 : 0 < ψ2) (hq2 : 0 < q2) (hB2 : 0 < B2) (hB21 : B2 < 1)
    (heq : recipPoly φ1 ψ1 q1 B1 = recipPoly φ2 ψ2 q2 B2) :
    φ1 = φ2 ∧ ψ1 = ψ2 ∧ q1 = q2 ∧ B1 = B2 := by
  have h1B1 : 0 < 1 - B1 := by linarith
  have h1B2 : 0 < 1 - B2 := by linarith
  have hφeq : φ1 = φ2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < (recipPoly φ2 ψ2 q2 B2) (-φ2) := by
        rw [recipPoly_apply_neg_phi hφ2 hψ2]; positivity
      have h0 : (recipPoly φ1 ψ1 q1 B1) (-φ2) = 0 :=
        recipPoly_eq_zero_of_lt_neg_phi hφ1 hψ1 (by linarith)
      rw [heq] at h0
      linarith
    · have hpos : 0 < (recipPoly φ1 ψ1 q1 B1) (-φ1) := by
        rw [recipPoly_apply_neg_phi hφ1 hψ1]; positivity
      have h0 : (recipPoly φ2 ψ2 q2 B2) (-φ1) = 0 :=
        recipPoly_eq_zero_of_lt_neg_phi hφ2 hψ2 (by linarith)
      rw [← heq] at h0
      linarith
  subst hφeq
  have hmax_eq : recipMaxExp φ1 ψ1 = recipMaxExp φ1 ψ2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := recipPoly_apply_max_pos hφ1 hψ2 hq2 hB2 hB21
      have h0 := recipPoly_eq_zero_of_gt_max (q := q1) (B := B1) hφ1 hψ1 hlt
      rw [heq] at h0
      linarith
    · have hpos := recipPoly_apply_max_pos hφ1 hψ1 hq1 hB1 hB11
      have h0 := recipPoly_eq_zero_of_gt_max (q := q2) (B := B2) hφ1 hψ2 hgt
      rw [← heq] at h0
      linarith
  have hψeq : ψ1 = ψ2 := by
    unfold recipMaxExp at hmax_eq
    split_ifs at hmax_eq with h1 h2 h3 h4 h5 h6
    all_goals linarith
  subst hψeq
  have hc1 : (1 + q1) ^ 2 / (1 - B1) = (1 + q2) ^ 2 / (1 - B2) := by
    have := congrArg (fun P => P (-φ1)) heq
    rwa [recipPoly_apply_neg_phi hφ1 hψ1, recipPoly_apply_neg_phi hφ1 hψ1] at this
  have hqB_from_ratio : 2 * q1 * (1 + q1) / (1 - B1) = 2 * q2 * (1 + q2) / (1 - B2) →
      q1 = q2 ∧ B1 = B2 := by
    intro hc2
    have hq_eq : q1 = q2 := by
      have hdiv : (2 * q1 * (1 + q1) / (1 - B1)) / ((1 + q1) ^ 2 / (1 - B1)) =
          (2 * q2 * (1 + q2) / (1 - B2)) / ((1 + q2) ^ 2 / (1 - B2)) := by
        rw [hc1, hc2]
      have h1q1 : (1 + q1 : ℝ) ≠ 0 := by linarith
      have h1q2 : (1 + q2 : ℝ) ≠ 0 := by linarith
      field_simp [h1B1.ne', h1B2.ne', h1q1, h1q2] at hdiv
      nlinarith
    subst hq_eq
    have hB_eq : B1 = B2 := by
      have h1q : (1 + q1) ^ 2 ≠ 0 := by positivity
      field_simp [h1B1.ne', h1B2.ne'] at hc1
      nlinarith
    exact ⟨rfl, hB_eq⟩
  by_cases hψφ : ψ1 = φ1
  · rcases hψφ with rfl
    have hval0 : ∀ (q B : ℝ), (recipPoly ψ1 ψ1 q B) 0 = -((2 * q + B) * (1 + q)) / (1 - B) := by
      intro q B
      unfold recipPoly
      simp only [Finsupp.add_apply]
      have h1 : (0 : ℝ) ≠ -ψ1 := by linarith
      have h2 : ψ1 - ψ1 = 0 := sub_self ψ1
      have h3 : (0 : ℝ) ≠ 2 * ψ1 - ψ1 := by linarith
      have h4 : (0 : ℝ) ≠ ψ1 := by linarith
      rw [Finsupp.single_eq_of_ne h1, h2, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h3, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h4]
      ring
    have hvalp : ∀ (q B : ℝ), (recipPoly ψ1 ψ1 q B) ψ1 = (q ^ 2 + B * q) / (1 - B) := by
      intro q B
      unfold recipPoly
      simp only [Finsupp.add_apply]
      have h1 : ψ1 ≠ -ψ1 := by linarith
      have h2 : ψ1 ≠ ψ1 - ψ1 := by linarith
      have h3 : 2 * ψ1 - ψ1 = ψ1 := by ring
      have h4 : ψ1 ≠ (0 : ℝ) := by linarith
      rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h3, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h4, Finsupp.single_eq_same]
      ring
    have h0eq : ((2 * q1 + B1) * (1 + q1)) / (1 - B1) = ((2 * q2 + B2) * (1 + q2)) / (1 - B2) := by
      have h0 := congrArg (fun P => P 0) heq
      rw [hval0, hval0] at h0
      linear_combination -h0
    have hpeq : (q1 ^ 2 + B1 * q1) / (1 - B1) = (q2 ^ 2 + B2 * q2) / (1 - B2) := by
      have hp := congrArg (fun P => P ψ1) heq
      rwa [hvalp, hvalp] at hp
    have hsq : ((1 + q1) * B1 / (1 - B1)) ^ 2 = ((1 + q2) * B2 / (1 - B2)) ^ 2 := by
      have hid : ∀ (q B : ℝ), 1 - B ≠ 0 →
          (((2 * q + B) * (1 + q)) / (1 - B)) ^ 2 -
            4 * ((1 + q) ^ 2 / (1 - B)) * ((q ^ 2 + B * q) / (1 - B)) =
          ((1 + q) * B / (1 - B)) ^ 2 := by
        intro q B hne
        field_simp [hne]
        ring
      rw [← hid q1 B1 h1B1.ne', ← hid q2 B2 h1B2.ne', h0eq, hc1, hpeq]
    have hBterm : (1 + q1) * B1 / (1 - B1) = (1 + q2) * B2 / (1 - B2) := by
      have hnn1 : 0 ≤ (1 + q1) * B1 / (1 - B1) := by positivity
      have hnn2 : 0 ≤ (1 + q2) * B2 / (1 - B2) := by positivity
      exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
    have hc2 : 2 * q1 * (1 + q1) / (1 - B1) = 2 * q2 * (1 + q2) / (1 - B2) := by
      have hsub1 : ((2 * q1 + B1) * (1 + q1)) / (1 - B1) - (1 + q1) * B1 / (1 - B1) =
          2 * q1 * (1 + q1) / (1 - B1) := by ring
      have hsub2 : ((2 * q2 + B2) * (1 + q2)) / (1 - B2) - (1 + q2) * B2 / (1 - B2) =
          2 * q2 * (1 + q2) / (1 - B2) := by ring
      rw [← hsub1, ← hsub2, h0eq, hBterm]
    obtain ⟨hqeq, hBeq⟩ := hqB_from_ratio hc2
    exact ⟨rfl, rfl, hqeq, hBeq⟩
  · have hval_diff : ∀ (q B : ℝ), (recipPoly φ1 ψ1 q B) (ψ1 - φ1) = -2 * q * (1 + q) / (1 - B) := by
      intro q B
      unfold recipPoly
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      have h1 : ψ1 - φ1 ≠ -φ1 := by linarith
      have h2 : ψ1 - φ1 ≠ 2 * ψ1 - φ1 := by linarith
      have h3 : ψ1 - φ1 ≠ (0 : ℝ) := fun h => hψφ (by linarith)
      have h4 : ψ1 - φ1 ≠ ψ1 := by linarith
      rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
        Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
      ring
    have hc2 : 2 * q1 * (1 + q1) / (1 - B1) = 2 * q2 * (1 + q2) / (1 - B2) := by
      have hd := congrArg (fun P => P (ψ1 - φ1)) heq
      rw [hval_diff, hval_diff] at hd
      linear_combination -hd
    obtain ⟨hqeq, hBeq⟩ := hqB_from_ratio hc2
    exact ⟨rfl, rfl, hqeq, hBeq⟩

private lemma countFreeMGF_contDiffAt_zero {φ ψ q B : ℝ} (hB1 : B < 1) (N : ℕ) :
    ContDiffAt ℝ N (countFreeMGF φ ψ q B) 0 := by
  unfold countFreeMGF mgfDenom
  have h1 : ContDiffAt ℝ N (fun s : ℝ => (1 - B) * Real.exp (φ * s)) 0 :=
    contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).exp)
  have hD : ContDiffAt ℝ N (fun s : ℝ => 1 + q - q * Real.exp (ψ * s)) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).exp))
  have h2 : ContDiffAt ℝ N
      (fun s : ℝ => (1 + q - q * Real.exp (ψ * s)) *
        ((1 + q - q * Real.exp (ψ * s)) - B * Real.exp (φ * s))) 0 :=
    hD.mul (hD.sub (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).exp)))
  refine h1.div h2 ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  have h1B : 1 - B ≠ 0 := by linarith
  have : (1 + q - q) * (1 + q - q - B) = 1 - B := by ring
  rw [this]
  exact h1B

private lemma countFreeMGF_zero {φ ψ q B : ℝ} (hB1 : B < 1) :
    countFreeMGF φ ψ q B 0 = 1 := by
  unfold countFreeMGF mgfDenom
  simp only [mul_zero, Real.exp_zero, mul_one]
  have h1B : 1 - B ≠ 0 := by linarith
  field_simp [h1B]
  ring

private lemma countFreeMGF_inv_eq_recip {φ ψ q B s : ℝ}
    (hB1 : B < 1) :
    (countFreeMGF φ ψ q B s)⁻¹ = countFreeRecip φ ψ q B s := by
  unfold countFreeMGF countFreeRecip mgfDenom
  have h1B : 1 - B ≠ 0 := by linarith
  have hexpφ : Real.exp (φ * s) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (-φ * s) = (Real.exp (φ * s))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have h2 : Real.exp ((ψ - φ) * s) = Real.exp (ψ * s) * (Real.exp (φ * s))⁻¹ := by
    rw [sub_mul, Real.exp_sub, div_eq_mul_inv]
  have h3 : Real.exp ((2 * ψ - φ) * s) = (Real.exp (ψ * s)) ^ 2 * (Real.exp (φ * s))⁻¹ := by
    rw [show (2 * ψ - φ) * s = (ψ * s + ψ * s) - φ * s by ring,
      Real.exp_sub, Real.exp_add, sq, div_eq_mul_inv]
  rw [h1, h2, h3]
  field_simp [h1B, hexpφ]
  ring

/-- **Theorem 2 (Count-Free 5-Exponential Moment Identifiability — Standalone Palomar Headline, eq. 4.1):**
Exact geometric--NB closed-form MGF and 5-term reciprocal, full global uniqueness of `(φ, ψ, q, B)`
from moments of orders `0` through `8` across all parameter regimes (`φ > ψ` including `φ = 2ψ`
and zero-constant `q² = B(1+q)`, `ψ > φ`, and `φ = ψ`) with zero genericity exceptions, plus
`X = B(1 - C) / (C(1 - B))`. -/
theorem thm_2_countfree_mgf_and_identifiability_proved :
    (∀ (φ ψ q B s : ℝ), 0 < φ → 0 < ψ → 0 < q → 0 < B → B < 1 →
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
      φ1 = φ2 ∧ ψ1 = ψ2 ∧ q1 = q2 ∧ B1 = B2) ∧
    (∀ (C X : ℝ), 0 < C → C < 1 → 0 ≤ X → X ≤ 1 →
      paramB C X * (1 - C) / (C * (1 - paramB C X)) = X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ q B s hφ hψ hq hB hB1 hDpos_lt hB_lt
    have hDpos : 0 < mgfDenom ψ q s := by unfold mgfDenom; linarith
    set D := mgfDenom ψ q s
    set r := B * Real.exp (φ * s) / D
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := (div_lt_one hDpos).mpr hB_lt
    have hgeom : HasSum (fun v : ℕ => r ^ v) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
    have hscaled := hgeom.mul_left ((1 - B) * Real.exp (φ * s) / D ^ 2)
    have hfun : (fun v : ℕ => (1 - B) * Real.exp (φ * s) / D ^ 2 * r ^ v) =
        (fun v : ℕ => (1 - B) * B ^ v * Real.exp (((v + 1 : ℕ) : ℝ) * φ * s) / D ^ (v + 2)) := by
      funext v
      have hexp : Real.exp (((v + 1 : ℕ) : ℝ) * φ * s) = Real.exp (φ * s) * (Real.exp (φ * s)) ^ v := by
        rw [show (((v + 1 : ℕ) : ℝ) * φ * s) = φ * s + (v : ℝ) * (φ * s) by push_cast; ring]
        rw [Real.exp_add, Real.exp_nat_mul]
      rw [hexp, show r ^ v = B ^ v * (Real.exp (φ * s)) ^ v / D ^ v by
        simp [r, div_pow, mul_pow]]
      rw [show D ^ (v + 2) = D ^ 2 * D ^ v by rw [← pow_add, add_comm]]
      field_simp [hDpos.ne']
    have hsum_val : (1 - B) * Real.exp (φ * s) / D ^ 2 * (1 - r)⁻¹ = countFreeMGF φ ψ q B s := by
      unfold countFreeMGF
      change (1 - B) * Real.exp (φ * s) / D ^ 2 * (1 - B * Real.exp (φ * s) / D)⁻¹ =
        (1 - B) * Real.exp (φ * s) / (D * (D - B * Real.exp (φ * s)))
      have hDB : D - B * Real.exp (φ * s) ≠ 0 := by linarith
      have h1r : 1 - B * Real.exp (φ * s) / D = (D - B * Real.exp (φ * s)) / D := by
        field_simp [hDpos.ne']
      rw [h1r]
      field_simp [hDpos.ne', hDB]
    rw [hfun, hsum_val] at hscaled
    exact ⟨hscaled, countFreeMGF_inv_eq_recip hB1⟩
  · intro φ1 ψ1 q1 B1 φ2 ψ2 q2 B2 hφ1 hψ1 hq1 hB1 hB11 hφ2 hψ2 hq2 hB2 hB21 hderivs
    have hinv_eq := lem_4_1_exponential_vandermonde_uniqueness_proved.2.2
      (countFreeMGF φ1 ψ1 q1 B1) (countFreeMGF φ2 ψ2 q2 B2) 8
      (countFreeMGF_contDiffAt_zero hB11 8) (countFreeMGF_contDiffAt_zero hB21 8)
      (countFreeMGF_zero hB11) (countFreeMGF_zero hB21) hderivs
    let P1 := recipPoly φ1 ψ1 q1 B1
    let P2 := recipPoly φ2 ψ2 q2 B2
    let P := P1 - P2
    have hsupp : P.support ⊆
        ({0, -φ1, ψ1 - φ1, 2 * ψ1 - φ1, ψ1, -φ2, ψ2 - φ2, 2 * ψ2 - φ2, ψ2} : Finset ℝ) := by
      intro x hx
      have hmem := Finset.mem_union.mp (Finsupp.support_sub hx)
      rcases hmem with h1 | h2
      · have := recipPoly_support_subset φ1 ψ1 q1 B1 h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto
      · have := recipPoly_support_subset φ2 ψ2 q2 B2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto
    have hcard : P.support.card ≤ 9 := by
      calc
        P.support.card ≤
            ({0, -φ1, ψ1 - φ1, 2 * ψ1 - φ1, ψ1, -φ2, ψ2 - φ2, 2 * ψ2 - φ2, ψ2} : Finset ℝ).card :=
          Finset.card_le_card hsupp
        _ ≤ 9 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
    have hzero : ∀ k < 9, iteratedDeriv k (evalExpPoly P) 0 = 0 := by
      intro k hk
      have hk8 : k ≤ 8 := Nat.lt_succ_iff.mp hk
      have hfun1 : evalExpPoly P1 = fun s => (countFreeMGF φ1 ψ1 q1 B1 s)⁻¹ := by
        funext s; rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB11]
      have hfun2 : evalExpPoly P2 = fun s => (countFreeMGF φ2 ψ2 q2 B2 s)⁻¹ := by
        funext s; rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB21]
      have hfunP : evalExpPoly P = fun s => evalExpPoly P1 s - evalExpPoly P2 s := by
        funext s; exact evalExpPoly_sub P1 P2 s
      rw [hfunP]
      have h1 : ContDiffAt ℝ k (evalExpPoly P1) 0 := by
        rw [hfun1]
        exact ((countFreeMGF_contDiffAt_zero hB11 k).inv (by rw [countFreeMGF_zero hB11]; norm_num))
      have h2 : ContDiffAt ℝ k (evalExpPoly P2) 0 := by
        rw [hfun2]
        exact ((countFreeMGF_contDiffAt_zero hB21 k).inv (by rw [countFreeMGF_zero hB21]; norm_num))
      have hsub : iteratedDeriv k (fun s => evalExpPoly P1 s - evalExpPoly P2 s) 0 =
          iteratedDeriv k (evalExpPoly P1) 0 - iteratedDeriv k (evalExpPoly P2) 0 :=
        iteratedDeriv_sub h1 h2
      rw [hsub, hfun1, hfun2, hinv_eq k hk8, sub_self]
    have hP0 : P = 0 := finsupp_eq_zero_of_iteratedDeriv_zero P 9 hcard hzero
    have hPeq : P1 = P2 := sub_eq_zero.mp hP0
    exact recipPoly_eq_iff_params hφ1 hψ1 hq1 hB1 hB11 hφ2 hψ2 hq2 hB2 hB21 hPeq
  · intro C X hC hC1 hX0 hX1
    unfold paramB
    have hden : 0 < 1 - C + C * X := by nlinarith
    have h1m : 1 - C * X / (1 - C + C * X) = (1 - C) / (1 - C + C * X) := by
      field_simp [hden.ne']
      ring
    rw [h1m]
    have h1C : 1 - C ≠ 0 := by linarith
    field_simp [hden.ne', hC.ne', h1C]

/-- **Theorem 3(a) (Zero-Truncated 24-Moment Identifiability — Standalone Palomar Headline):**
Equality of the first `24` positive-order zero-truncated intensity moments (`M^{(k)}(0) / a`,
`1 ≤ k ≤ 24`) uniquely identifies `(φ, ψ, q, B, a)` without exception via 25-term Vandermonde
independence and `s → -∞` asymptotics, plus the `F ≥ k` degree-`< k` polynomial vanishing lemma. -/
theorem thm_3_a_zero_truncated_24moment_identifiability_proved :
    (∀ (φ1 ψ1 q1 B1 a1 φ2 ψ2 q2 B2 a2 : ℝ),
      0 < φ1 → 0 < ψ1 → 0 < q1 → 0 < B1 → B1 < 1 → 0 < a1 → a1 ≤ 1 →
      0 < φ2 → 0 < ψ2 → 0 < q2 → 0 < B2 → B2 < 1 → 0 < a2 → a2 ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 24 →
        iteratedDeriv k (countFreeMGF φ1 ψ1 q1 B1) 0 / a1 =
        iteratedDeriv k (countFreeMGF φ2 ψ2 q2 B2) 0 / a2) →
      φ1 = φ2 ∧ ψ1 = ψ2 ∧ q1 = q2 ∧ B1 = B2 ∧ a1 = a2) ∧
    (∀ (P : Polynomial ℝ),
      Filter.Tendsto (fun x : ℝ => P.eval x) Filter.atTop (nhds 0) → P = 0) := by
  constructor
  · intro φ1 ψ1 q1 B1 a1 φ2 ψ2 q2 B2 a2 hφ1 hψ1 hq1 hB1 hB11 ha1 _ hφ2 hψ2 hq2 hB2 hB21 ha2 _ hmoms
    let r : ℝ := a2 / a1
    let M1 := countFreeMGF φ1 ψ1 q1 B1
    let M2 := countFreeMGF φ2 ψ2 q2 B2
    let P1 := recipPoly φ1 ψ1 q1 B1
    let P2 := recipPoly φ2 ψ2 q2 B2
    let F : ℝ →₀ ℝ := P1 - (1 - r) • mulExpPoly P1 P2 - r • P2
    let S1 : Finset ℝ := {-φ1, ψ1 - φ1, 2 * ψ1 - φ1, 0, ψ1}
    let S2 : Finset ℝ := {-φ2, ψ2 - φ2, 2 * ψ2 - φ2, 0, ψ2}
    have h0S1 : (0 : ℝ) ∈ S1 := by simp [S1]
    have h0S2 : (0 : ℝ) ∈ S2 := by simp [S2]
    have hP1S1 : P1.support ⊆ S1 := recipPoly_support_subset φ1 ψ1 q1 B1
    have hP2S2 : P2.support ⊆ S2 := recipPoly_support_subset φ2 ψ2 q2 B2
    have hFsupp : F.support ⊆ S1.image₂ (· + ·) S2 := by
      intro x hx
      have h1 := Finset.mem_union.mp (Finsupp.support_sub hx)
      rcases h1 with h12 | h3
      · have h2 := Finset.mem_union.mp (Finsupp.support_sub h12)
        rcases h2 with hP1 | hmul
        · exact Finset.mem_image₂.mpr ⟨x, hP1S1 hP1, 0, h0S2, add_zero x⟩
        · have hm := mulExpPoly_support_subset P1 P2 (Finsupp.support_smul hmul)
          rcases Finset.mem_image₂.mp hm with ⟨a, ha, b, hb, rfl⟩
          exact Finset.mem_image₂.mpr ⟨a, hP1S1 ha, b, hP2S2 hb, rfl⟩
      · have hP2 := Finsupp.support_smul h3
        exact Finset.mem_image₂.mpr ⟨0, h0S1, x, hP2S2 hP2, zero_add x⟩
    have hcardS1 : S1.card ≤ 5 := by
      dsimp only [S1]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have hcardS2 : S2.card ≤ 5 := by
      dsimp only [S2]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have hcardF : F.support.card ≤ 25 := by
      calc
        F.support.card ≤ (S1.image₂ (· + ·) S2).card := Finset.card_le_card hFsupp
        _ ≤ S1.card * S2.card := Finset.card_image₂_le _ _ _
        _ ≤ 5 * 5 := Nat.mul_le_mul hcardS1 hcardS2
        _ = 25 := by norm_num
    let G : ℝ → ℝ := fun s => M2 s - (1 - r + r * M1 s)
    have hG_cd : ContDiffAt ℝ 24 G 0 :=
      (countFreeMGF_contDiffAt_zero hB21 24).sub
        (contDiffAt_const.add (contDiffAt_const.mul (countFreeMGF_contDiffAt_zero hB11 24)))
    have hG_zero : ∀ k ≤ 24, iteratedDeriv k G 0 = 0 := by
      intro k hk
      cases k with
      | zero =>
        simp only [iteratedDeriv_zero, G, M1, M2, countFreeMGF_zero hB11, countFreeMGF_zero hB21]
        ring
      | succ m =>
        have hM2_cd : ContDiffAt ℝ (m + 1) M2 0 := countFreeMGF_contDiffAt_zero hB21 (m + 1)
        have hM1_cd : ContDiffAt ℝ (m + 1) M1 0 := countFreeMGF_contDiffAt_zero hB11 (m + 1)
        have hsub : iteratedDeriv (m + 1) G 0 =
            iteratedDeriv (m + 1) M2 0 -
              iteratedDeriv (m + 1) (fun s => (1 - r) + r * M1 s) 0 :=
          iteratedDeriv_sub hM2_cd (contDiffAt_const.add (contDiffAt_const.mul hM1_cd))
        have hadd : iteratedDeriv (m + 1) (fun s => (1 - r) + r * M1 s) 0 =
            iteratedDeriv (m + 1) (fun _ : ℝ => 1 - r) 0 +
              iteratedDeriv (m + 1) (fun s => r * M1 s) 0 :=
          iteratedDeriv_add contDiffAt_const (contDiffAt_const.mul hM1_cd)
        have hconst0 : iteratedDeriv (m + 1) (fun _ : ℝ => 1 - r) 0 = 0 := by
          simp [iteratedDeriv_const]
        have hmul_c : iteratedDeriv (m + 1) (fun s => r * M1 s) 0 =
            r * iteratedDeriv (m + 1) M1 0 :=
          iteratedDeriv_const_mul r hM1_cd
        rw [hsub, hadd, hconst0, zero_add, hmul_c]
        have hm := hmoms (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hk
        have hM2eq : iteratedDeriv (m + 1) M2 0 = r * iteratedDeriv (m + 1) M1 0 := by
          dsimp only [r, M1, M2] at hm ⊢
          field_simp [ha1.ne', ha2.ne'] at hm ⊢
          linarith
        linarith
    have hF_ev : evalExpPoly F =ᶠ[nhds 0]
        (fun s => (evalExpPoly P1 s * evalExpPoly P2 s) * G s) := by
      have hne1 : ∀ᶠ s in nhds (0 : ℝ), M1 s ≠ 0 :=
        (countFreeMGF_contDiffAt_zero hB11 0).continuousAt.eventually_ne
          (by rw [countFreeMGF_zero hB11]; norm_num)
      have hne2 : ∀ᶠ s in nhds (0 : ℝ), M2 s ≠ 0 :=
        (countFreeMGF_contDiffAt_zero hB21 0).continuousAt.eventually_ne
          (by rw [countFreeMGF_zero hB21]; norm_num)
      filter_upwards [hne1, hne2] with s hs1 hs2
      have h1 : evalExpPoly P1 s = (M1 s)⁻¹ := by
        rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB11]
      have h2 : evalExpPoly P2 s = (M2 s)⁻¹ := by
        rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB21]
      simp only [F, evalExpPoly_sub, evalExpPoly_smul, evalExpPoly_mulExpPoly, G]
      rw [h1, h2]
      field_simp [hs1, hs2]
      ring
    have hF_deriv0 : ∀ k < 25, iteratedDeriv k (evalExpPoly F) 0 = 0 := by
      intro k hk
      have hk24 : k ≤ 24 := Nat.lt_succ_iff.mp hk
      rw [iteratedDeriv_eq_of_eventuallyEq hF_ev k]
      have hA_cd : ContDiffAt ℝ k (fun s => evalExpPoly P1 s * evalExpPoly P2 s) 0 := by
        have h1 : ContDiffAt ℝ k (evalExpPoly P1) 0 := by
          have : evalExpPoly P1 = fun s => (M1 s)⁻¹ := by
            funext s; rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB11]
          rw [this]
          exact (countFreeMGF_contDiffAt_zero hB11 k).inv (by rw [countFreeMGF_zero hB11]; norm_num)
        have h2 : ContDiffAt ℝ k (evalExpPoly P2) 0 := by
          have : evalExpPoly P2 = fun s => (M2 s)⁻¹ := by
            funext s; rw [evalExpPoly_recipPoly, countFreeMGF_inv_eq_recip hB21]
          rw [this]
          exact (countFreeMGF_contDiffAt_zero hB21 k).inv (by rw [countFreeMGF_zero hB21]; norm_num)
        exact h1.mul h2
      have hleib := iteratedDeriv_mul hA_cd (hG_cd.of_le (by exact_mod_cast hk24))
      change iteratedDeriv k ((fun s => evalExpPoly P1 s * evalExpPoly P2 s) * G) 0 = 0
      rw [hleib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hG_zero (k - j) (by omega), mul_zero]
    have hF0 : F = 0 := finsupp_eq_zero_of_iteratedDeriv_zero F 25 hcardF hF_deriv0
    have hmin_eval : F (-(φ1 + φ2)) = 0 := by rw [hF0]; rfl
    have hP1_min : P1 (-(φ1 + φ2)) = 0 :=
      recipPoly_eq_zero_of_lt_neg_phi hφ1 hψ1 (by linarith)
    have hP2_min : P2 (-(φ1 + φ2)) = 0 :=
      recipPoly_eq_zero_of_lt_neg_phi hφ2 hψ2 (by linarith)
    have hmul_min : (mulExpPoly P1 P2) (-(φ1 + φ2)) = P1 (-φ1) * P2 (-φ2) := by
      rw [mulExpPoly_apply]
      have hmem1 : -φ1 ∈ P1.support := by
        rw [Finsupp.mem_support_iff, recipPoly_apply_neg_phi hφ1 hψ1]
        have h1B1 : 0 < 1 - B1 := by linarith
        positivity
      have hmem2 : -φ2 ∈ P2.support := by
        rw [Finsupp.mem_support_iff, recipPoly_apply_neg_phi hφ2 hψ2]
        have h1B2 : 0 < 1 - B2 := by linarith
        positivity
      have hge1 : ∀ a ∈ P1.support, -φ1 ≤ a := by
        intro a ha
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp ha) (recipPoly_eq_zero_of_lt_neg_phi hφ1 hψ1 (not_le.mp hlt))
      have hge2 : ∀ b ∈ P2.support, -φ2 ≤ b := by
        intro b hb
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp hb) (recipPoly_eq_zero_of_lt_neg_phi hφ2 hψ2 (not_le.mp hlt))
      rw [Finset.sum_eq_single (-φ1)]
      · rw [Finset.sum_eq_single (-φ2)]
        · have heq : -φ1 + -φ2 = -(φ1 + φ2) := by ring
          rw [heq, Finsupp.single_eq_same]
        · intro b hb hne
          have hgt : -φ2 < b := lt_of_le_of_ne (hge2 b hb) (Ne.symm hne)
          exact Finsupp.single_eq_of_ne (by linarith)
        · intro h; exact absurd hmem2 h
      · intro a ha hne
        refine Finset.sum_eq_zero fun b hb => ?_
        have hgt : -φ1 < a := lt_of_le_of_ne (hge1 a ha) (Ne.symm hne)
        have hgb : -φ2 ≤ b := hge2 b hb
        exact Finsupp.single_eq_of_ne (by linarith)
      · intro h; exact absurd hmem1 h
    have hr1 : r = 1 := by
      simp only [F, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hP1_min, hP2_min,
        hmul_min] at hmin_eval
      have hprod_pos : 0 < P1 (-φ1) * P2 (-φ2) := by
        rw [recipPoly_apply_neg_phi hφ1 hψ1, recipPoly_apply_neg_phi hφ2 hψ2]
        have h1B1 : 0 < 1 - B1 := by linarith
        have h1B2 : 0 < 1 - B2 := by linarith
        positivity
      nlinarith
    have ha_eq : a1 = a2 := by
      dsimp only [r] at hr1
      exact ((div_eq_one_iff_eq ha1.ne').mp hr1).symm
    subst ha_eq
    have hderiv8 : ∀ k ≤ 8,
        iteratedDeriv k (countFreeMGF φ1 ψ1 q1 B1) 0 =
        iteratedDeriv k (countFreeMGF φ2 ψ2 q2 B2) 0 := by
      intro k hk
      cases k with
      | zero =>
        simp only [iteratedDeriv_zero, countFreeMGF_zero hB11, countFreeMGF_zero hB21]
      | succ m =>
        have hm := hmoms (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (by omega)
        exact (div_left_inj' ha1.ne').mp hm
    obtain ⟨h1, h2, h3, h4⟩ := thm_2_countfree_mgf_and_identifiability_proved.2.1
      φ1 ψ1 q1 B1 φ2 ψ2 q2 B2 hφ1 hψ1 hq1 hB1 hB11 hφ2 hψ2 hq2 hB2 hB21 hderiv8
    exact ⟨h1, h2, h3, h4, rfl⟩
  · intro P hlim
    by_contra hPne
    by_cases hdeg : P.natDegree = 0
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hcne : P.coeff 0 ≠ 0 := fun h => hPne (by rw [hPC, h, map_zero])
      have hconst : Filter.Tendsto (fun x : ℝ => P.eval x) Filter.atTop (nhds (P.coeff 0)) := by
        have hfun : (fun x : ℝ => P.eval x) = fun _ => P.coeff 0 := by
          funext x
          conv_lhs => rw [hPC]
          exact Polynomial.eval_C
        rw [hfun]
        exact tendsto_const_nhds
      exact hcne (tendsto_nhds_unique hconst hlim)
    · have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
      rcases lt_or_gt_of_ne hlc with hneg | hpos
      · have hbot : Filter.Tendsto (fun x : ℝ => P.eval x) Filter.atTop Filter.atBot :=
          Polynomial.tendsto_atBot_of_leadingCoeff_nonpos P hdeg_pos hneg.le
        have hev1 : ∀ᶠ x in Filter.atTop, P.eval x < -1 := hbot.eventually (Filter.eventually_lt_atBot (-1))
        have hev2 : ∀ᶠ x in Filter.atTop, -1 < P.eval x :=
          hlim.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
        obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
        linarith
      · have htop : Filter.Tendsto (fun x : ℝ => P.eval x) Filter.atTop Filter.atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdeg_pos hpos.le
        have hev1 : ∀ᶠ x in Filter.atTop, 1 < P.eval x := htop.eventually (Filter.eventually_gt_atTop 1)
        have hev2 : ∀ᶠ x in Filter.atTop, P.eval x < 1 :=
          hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
        obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
        linarith

/-- **Theorem 3(b) (Four-Category Two-Exponential Tail Recurrence — Standalone Palomar Headline, eq. 4.2):**
Exact ascertainment `a`, tail formula `S_j = A₀ C^j - B₀ d^j`, strictly negative Hankel
determinant `S₀ S₂ - S₁² = -A₀ B₀ (C - d)² < 0`, unique root and parameter recovery from
`(S₀, S₁, S₂, S₃)`, and raw-moment vs. centered-covariance unbiasing gap. -/
theorem thm_3_b_four_category_tail_recurrence_proved :
    ∀ (C u η : ℝ), 0 < C → C < 1 → 0 < u → u < 1 → 0 < η → η < 1 →
      let d := C * η
      let a := ztAscertainment C u η
      let A0 := 1 / a
      let B0 := A0 - 1
      let S := ztTail C u η
      0 < a ∧ a < 1 ∧ 0 < d ∧ d < C ∧
      HasSum (fun k : ℕ => geomWeight C (k + 1) * (1 - u * η ^ k)) a ∧
      (∀ j : ℕ,
        HasSum (fun k : ℕ => geomWeight C (j + k + 1) * (1 - u * η ^ (j + k)) / a) (S j)) ∧
      B0 = (1 - C) * u / (a * (1 - d)) ∧
      S 0 * S 2 - (S 1) ^ 2 = -(A0 * B0 * (C - d) ^ 2) ∧
      S 0 * S 2 - (S 1) ^ 2 < 0 ∧
      (∃! p : ℝ × ℝ, S 2 = p.1 * S 1 - p.2 * S 0 ∧ S 3 = p.1 * S 2 - p.2 * S 1) ∧
      (let e := C + d
       let pr := C * d
       (e + Real.sqrt (e ^ 2 - 4 * pr)) / 2 = C ∧
       (e - Real.sqrt (e ^ 2 - 4 * pr)) / 2 = d ∧
       (S 1 - d) / (C - d) = A0 ∧
       1 / A0 = a ∧
       B0 * a * (1 - d) / (1 - C) = u ∧
       d / C = η) ∧
      (∀ (n : ℕ) (mU mW covUW : ℝ), 0 < mU → 0 < mW →
        let ret := 1 - u * η ^ (n - 1)
        let rawUW_trunc := (covUW + mU * mW) / ret
        let mU_trunc := mU / ret
        let mW_trunc := mW / ret
        ret * rawUW_trunc - (ret * mU_trunc) * (ret * mW_trunc) = covUW ∧
        ret * (rawUW_trunc - mU_trunc * mW_trunc) - covUW =
          -(u * η ^ (n - 1) * mU * mW / ret)) := by
  intro C u η hC hC1 hu hu1 hη hη1
  dsimp only
  set d := C * η
  set a := ztAscertainment C u η
  set A0 := 1 / a
  set B0 := A0 - 1
  set S := ztTail C u η
  have hd0 : 0 < d := mul_pos hC hη
  have hdC : d < C := by nlinarith
  have hd1 : d < 1 := lt_trans hdC hC1
  have h1C : 0 < 1 - C := by linarith
  have h1d : 0 < 1 - d := by linarith
  have hfrac_pos : 0 < (1 - C) * u / (1 - d) := by positivity
  have hfrac_lt1 : (1 - C) * u / (1 - d) < 1 := by
    rw [div_lt_one h1d]
    nlinarith
  have ha0 : 0 < a := by
    change 0 < 1 - (1 - C) * u / (1 - d)
    linarith
  have ha1 : a < 1 := by
    change 1 - (1 - C) * u / (1 - d) < 1
    linarith
  have hB0_eq : B0 = (1 - C) * u / (a * (1 - d)) := by
    dsimp only [B0, A0]
    have ha_def : a = 1 - (1 - C) * u / (1 - d) := rfl
    have h1ma : 1 - a = (1 - C) * u / (1 - d) := by linarith
    have : 1 / a - 1 = (1 - a) / a := by field_simp [ha0.ne']
    rw [this, h1ma]
    field_simp [ha0.ne', h1d.ne']
  have hhasSum_a : HasSum (fun k : ℕ => geomWeight C (k + 1) * (1 - u * η ^ k)) a := by
    have h1 := (hasSum_geometric_of_lt_one hC.le hC1).mul_left (1 - C)
    have h2 := (hasSum_geometric_of_lt_one hd0.le hd1).mul_left ((1 - C) * u)
    have hsub := h1.sub h2
    have hfun : (fun k : ℕ => (1 - C) * C ^ k - (1 - C) * u * d ^ k) =
        (fun k : ℕ => geomWeight C (k + 1) * (1 - u * η ^ k)) := by
      funext k
      simp only [geomWeight, Nat.add_sub_cancel, d, mul_pow]
      ring
    have hval : (1 - C) * (1 - C)⁻¹ - (1 - C) * u * (1 - d)⁻¹ = a := by
      change (1 - C) * (1 - C)⁻¹ - (1 - C) * u * (1 - d)⁻¹ = 1 - (1 - C) * u / (1 - d)
      field_simp [h1C.ne', h1d.ne']
    rwa [hfun, hval] at hsub
  have hhasSum_S : ∀ j : ℕ,
      HasSum (fun k : ℕ => geomWeight C (j + k + 1) * (1 - u * η ^ (j + k)) / a) (S j) := by
    intro j
    have h1 := (hasSum_geometric_of_lt_one hC.le hC1).mul_left ((1 - C) * C ^ j / a)
    have h2 := (hasSum_geometric_of_lt_one hd0.le hd1).mul_left ((1 - C) * u * d ^ j / a)
    have hsub := h1.sub h2
    have hfun : (fun k : ℕ => (1 - C) * C ^ j / a * C ^ k - (1 - C) * u * d ^ j / a * d ^ k) =
        (fun k : ℕ => geomWeight C (j + k + 1) * (1 - u * η ^ (j + k)) / a) := by
      funext k
      simp only [geomWeight, Nat.add_sub_cancel, d, pow_add, mul_pow]
      ring
    have hval : (1 - C) * C ^ j / a * (1 - C)⁻¹ - (1 - C) * u * d ^ j / a * (1 - d)⁻¹ = S j := by
      change _ = A0 * C ^ j - B0 * d ^ j
      rw [hB0_eq]
      dsimp only [A0]
      field_simp [h1C.ne', h1d.ne', ha0.ne']
    rwa [hfun, hval] at hsub
  have hS0 : S 0 = 1 := by
    show A0 * C ^ 0 - B0 * d ^ 0 = 1
    dsimp only [B0]; ring
  have hS1 : S 1 = A0 * C - B0 * d := by
    show A0 * C ^ 1 - B0 * d ^ 1 = A0 * C - B0 * d; ring
  have hS2 : S 2 = A0 * C ^ 2 - B0 * d ^ 2 := rfl
  have hS3 : S 3 = A0 * C ^ 3 - B0 * d ^ 3 := rfl
  have hA0pos : 0 < A0 := by positivity
  have hB0pos : 0 < B0 := by
    rw [hB0_eq]; positivity
  have hHankel : S 0 * S 2 - (S 1) ^ 2 = -(A0 * B0 * (C - d) ^ 2) := by
    rw [hS0, hS1, hS2]
    have hAB : A0 - B0 = 1 := by dsimp only [B0]; ring
    nlinarith
  have hHankel_neg : S 0 * S 2 - (S 1) ^ 2 < 0 := by
    rw [hHankel]
    have hpos : 0 < A0 * B0 * (C - d) ^ 2 := by
      have : 0 < C - d := by linarith
      positivity
    linarith
  have hexuniq : ∃! p : ℝ × ℝ, S 2 = p.1 * S 1 - p.2 * S 0 ∧ S 3 = p.1 * S 2 - p.2 * S 1 := by
    refine ⟨(C + d, C * d), ?_, ?_⟩
    · constructor
      · rw [hS0, hS1, hS2]
        have hAB : A0 - B0 = 1 := by dsimp only [B0]; ring
        nlinarith
      · rw [hS1, hS2, hS3]; ring
    · rintro ⟨e, pr⟩ ⟨he1, he2⟩
      have hrec1 : S 2 = (C + d) * S 1 - (C * d) * S 0 := by
        rw [hS0, hS1, hS2]
        have hAB : A0 - B0 = 1 := by dsimp only [B0]; ring
        nlinarith
      have hrec2 : S 3 = (C + d) * S 2 - (C * d) * S 1 := by
        rw [hS1, hS2, hS3]; ring
      have h1 : (e - (C + d)) * S 1 - (pr - C * d) * S 0 = 0 := by linarith
      have h2 : (e - (C + d)) * S 2 - (pr - C * d) * S 1 = 0 := by linarith
      have hdet : S 0 * S 2 - (S 1) ^ 2 ≠ 0 := hHankel_neg.ne
      have he_eq : e = C + d := by
        have hcomb : (e - (C + d)) * (S 0 * S 2 - (S 1) ^ 2) = 0 := by
          linear_combination S 0 * h2 - S 1 * h1
        rcases mul_eq_zero.mp hcomb with h0 | h0
        · linarith
        · exact absurd h0 hdet
      have hpr_eq : pr = C * d := by
        rw [he_eq, sub_self, zero_mul, zero_sub, hS0, mul_one] at h1
        linarith
      exact Prod.ext he_eq hpr_eq
  have hquad :
      (let e := C + d
       let pr := C * d
       (e + Real.sqrt (e ^ 2 - 4 * pr)) / 2 = C ∧
       (e - Real.sqrt (e ^ 2 - 4 * pr)) / 2 = d ∧
       (S 1 - d) / (C - d) = A0 ∧
       1 / A0 = a ∧
       B0 * a * (1 - d) / (1 - C) = u ∧
       d / C = η) := by
    dsimp only
    have hsqrt : Real.sqrt ((C + d) ^ 2 - 4 * (C * d)) = C - d := by
      rw [show (C + d) ^ 2 - 4 * (C * d) = (C - d) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [hsqrt]
    refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩
    · rw [hS1]
      have hCd : C - d ≠ 0 := by linarith
      have hAB : B0 = A0 - 1 := rfl
      rw [hAB]
      field_simp [hCd]
      ring
    · dsimp only [A0]
      field_simp [ha0.ne']
    · rw [hB0_eq]
      field_simp [ha0.ne', h1d.ne', h1C.ne']
    · dsimp only [d]
      field_simp [hC.ne']
  have hunbias : ∀ (n : ℕ) (mU mW covUW : ℝ), 0 < mU → 0 < mW →
      let ret := 1 - u * η ^ (n - 1)
      let rawUW_trunc := (covUW + mU * mW) / ret
      let mU_trunc := mU / ret
      let mW_trunc := mW / ret
      ret * rawUW_trunc - (ret * mU_trunc) * (ret * mW_trunc) = covUW ∧
      ret * (rawUW_trunc - mU_trunc * mW_trunc) - covUW =
        -(u * η ^ (n - 1) * mU * mW / ret) := by
    intro n mU mW covUW _ _
    dsimp only
    have hηpow : η ^ (n - 1) ≤ 1 := pow_le_one₀ hη.le hη1.le
    have hret : 0 < 1 - u * η ^ (n - 1) := by nlinarith
    constructor <;> (field_simp [hret.ne']; ring)
  exact ⟨ha0, ha1, hd0, hdC, hhasSum_a, hhasSum_S, hB0_eq, hHankel, hHankel_neg, hexuniq, hquad, hunbias⟩

/-- **Theorem 3(c) (Sparse-Safe Second-Difference Ascertainment Law — Standalone Palomar Headline, eq. 4.3):**
Exact quadratic recovery of `C` without coalescing roots and exact second-difference recovery of
ascertainment `a` from separated intervals `(U, W)` and from full-horizon falling-factorial counts. -/
theorem thm_3_c_sparse_safe_second_difference_proved :
    (∀ (C a IO IP : ℝ), 0 < C → C < 1 → 0 < a → 0 < IO → 0 < IP →
      let y1 := (1 - C) / a * IO
      let y2 := (1 - C) * C / a * (IO + IP)
      let y3 := (1 - C) * C ^ 2 / a * (IO + 2 * IP)
      C ^ 2 * y1 - 2 * C * y2 + y3 = 0 ∧
      C < y2 / y1 ∧
      y2 / y1 - Real.sqrt ((y2 / y1) ^ 2 - y3 / y1) = C) ∧
    (∀ (a OU PU OW PW K1 Δ : ℝ), 0 < a → 0 < PU → 0 < PW →
      let U1U := OU / a
      let U2U := (OU + PU) / a
      let U1W := OW / a
      let U2W := (OW + PW) / a
      let V1 := (K1 + OU * OW) / a
      let V2 := (K1 + Δ + (OU + PU) * (OW + PW)) / a
      let V3 := (K1 + 2 * Δ + (OU + 2 * PU) * (OW + 2 * PW)) / a
      V3 - 2 * V2 + V1 = 2 / a * (PU * PW) ∧
      (V3 - 2 * V2 + V1) / (2 * (U2U - U1U) * (U2W - U1W)) = a) ∧
    (∀ (a IO IP Ktot Δtot : ℝ), 0 < a → 0 < IP →
      let U1 := IO / a
      let U2 := (IO + IP) / a
      let V1 := (Ktot + IO ^ 2) / a
      let V2 := (Ktot + Δtot + (IO + IP) ^ 2) / a
      let V3 := (Ktot + 2 * Δtot + (IO + 2 * IP) ^ 2) / a
      (V3 - 2 * V2 + V1) / (2 * (U2 - U1) ^ 2) = a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C a IO IP hC hC1 ha hIO hIP
    dsimp only
    have h1C : 1 - C ≠ 0 := by linarith
    have hy1 : (1 - C) / a * IO ≠ 0 := by
      have : 0 < 1 - C := by linarith
      positivity
    have hq0 : C ^ 2 * ((1 - C) / a * IO) - 2 * C * ((1 - C) * C / a * (IO + IP)) +
        (1 - C) * C ^ 2 / a * (IO + 2 * IP) = 0 := by
      field_simp [ha.ne']
      ring
    have hr2 : (1 - C) * C / a * (IO + IP) / ((1 - C) / a * IO) = C * (1 + IP / IO) := by
      field_simp [h1C, ha.ne', hIO.ne']
    have hr3 : (1 - C) * C ^ 2 / a * (IO + 2 * IP) / ((1 - C) / a * IO) =
        C ^ 2 * (1 + 2 * IP / IO) := by
      field_simp [h1C, ha.ne', hIO.ne']
    refine ⟨hq0, ?_, ?_⟩
    · rw [hr2]
      have : 0 < C * (IP / IO) := by positivity
      linarith
    · rw [hr2, hr3]
      have hdisc : (C * (1 + IP / IO)) ^ 2 - C ^ 2 * (1 + 2 * IP / IO) = (C * (IP / IO)) ^ 2 := by
        ring
      rw [hdisc, Real.sqrt_sq (by positivity)]
      ring
  · intro a OU PU OW PW K1 Δ ha hPU hPW
    dsimp only
    constructor
    · field_simp [ha.ne']; ring
    · field_simp [ha.ne', hPU.ne', hPW.ne']; ring
  · intro a IO IP Ktot Δtot ha hIP
    dsimp only
    field_simp [ha.ne', hIP.ne']; ring

/-- **Theorem 3(b) Edge-Product Cancellation and `h(t)` ODE Equivalence:**
Multiplying `Q(x_e) / Q(y_e)` over any `n`-tip tree cancels internal endpoints to
`Q(R) ∏_{i < n-1} Q(t_i)`, and `h = 1 - ζ / (1 - p)` satisfies the exact ODE induced by
`p' = (λ - μ) p - λ p²` and `ζ' = μ - (λ + μ + ψ) ζ + λ ζ²`. -/
theorem lem_4_2_zero_truncation_edge_product_proved :
    (∀ (n : ℕ) (Q : ℝ → ℝ) (R : ℝ) (parentAge childAge : Fin (2 * n - 1) → ℝ)
        (splits : Fin (n - 1) → ℝ),
      (∀ x, Q x ≠ 0) →
      (∏ e : Fin (2 * n - 1), Q (parentAge e)) = Q R * (∏ i : Fin (n - 1), Q (splits i)) ^ 2 →
      (∏ e : Fin (2 * n - 1), Q (childAge e)) = ∏ i : Fin (n - 1), Q (splits i) →
      (∏ e : Fin (2 * n - 1), Q (parentAge e) / Q (childAge e)) =
        Q R * ∏ i : Fin (n - 1), Q (splits i)) ∧
    (∀ (t : ℝ) (lam mu psi p zeta : ℝ → ℝ),
      p t < 1 →
      HasDerivAt p ((lam t - mu t) * p t - lam t * (p t) ^ 2) t →
      HasDerivAt zeta (mu t - (lam t + mu t + psi t) * zeta t + lam t * (zeta t) ^ 2) t →
      let h : ℝ → ℝ := fun u => 1 - zeta u / (1 - p u)
      HasDerivAt h
        (psi t * (1 - h t) +
          (lam t * (1 - p t) - mu t / (1 - p t)) * h t -
          lam t * (1 - p t) * (h t) ^ 2) t) := by
  constructor
  · intro n Q R parentAge childAge splits hQ hnum hden
    rw [Finset.prod_div_distrib, hnum, hden]
    have hprod_ne : (∏ i : Fin (n - 1), Q (splits i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hQ (splits i))
    field_simp [hprod_ne]
  · intro t lam mu psi p zeta hp1 hdp hdz
    dsimp only
    have h1p : 1 - p t ≠ 0 := by linarith
    have hd_den : HasDerivAt (fun u => 1 - p u)
        (-((lam t - mu t) * p t - lam t * (p t) ^ 2)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub hdp
      rwa [zero_sub] at h
    have hd_quot := hdz.div hd_den h1p
    have hd_h := (hasDerivAt_const t (1 : ℝ)).sub hd_quot
    convert hd_h using 1
    field_simp [h1p]
    ring

end UnplacedFossils
