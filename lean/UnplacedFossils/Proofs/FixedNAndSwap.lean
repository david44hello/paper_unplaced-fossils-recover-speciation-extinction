/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import UnplacedFossils.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Fixed-Size Conditioning Classification and Constant-Ratio Swap Subfamily

Complete unconditional pure-Mathlib proofs of Theorem 4(a)–(c) from
*Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees*:
- Fixed-`n` exact binomial--Negative-Binomial MGF identity and minimal support limit `φ`,
- Complex poles `s_k = (log(1 + 1/q) + 2π i k) / ψ` of exact order `n + 1` and recovery of
  `(ψ, q, X)`,
- Complete one-parameter `C`-family invariance,
- Incomplete (`ρ < 1`) versus complete (`ρ = 1`) living sampling dichotomy,
- Complete constant-ratio swap characterization (`λ / μ ≡ c`) at `ρ = 1`.
-/

namespace UnplacedFossils

open scoped BigOperators

private lemma const_of_hasDerivAt_zero_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn f (Set.Icc a t) := fun x hx =>
      (hf x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a t, HasDerivAt f 0 x := fun x hx =>
      hf x ⟨hx.1.le, hx.2.le.trans ht.2⟩
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : f t - f a = 0 := by
      have h' := (eq_div_iff hne).mp hslope
      linarith
    linarith

private lemma const_of_hasDerivAt_zero_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b, f t₁ = f t₂ := by
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · have hsub : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt f 0 t := fun t ht =>
      hf t ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
    exact (const_of_hasDerivAt_zero_Icc hsub t₂ ⟨hle, le_rfl⟩).symm
  · have hsub : ∀ t ∈ Set.Icc t₂ t₁, HasDerivAt f 0 t := fun t ht =>
      hf t ⟨lt_of_lt_of_le ht₂.1 ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    exact const_of_hasDerivAt_zero_Icc hsub t₁ ⟨hle, le_rfl⟩

/-- **Theorem 4(a) Part 1 (Fixed-`n` Exact MGF Sum and Minimal Support Limit, eq. 5.1):**
Exact finite binomial--NB sum formula for `M_n(s)` and exact minimal support limit
`lim_{s → -∞} s⁻¹ log M_n(s) = φ`. -/
theorem thm_4_a_fixed_n_mgf_and_support_limit_proved :
    (∀ (φ ψ q X s : ℝ) (n : ℕ), 1 ≤ n → mgfDenom ψ q s ≠ 0 →
      (∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℝ) * X ^ k * (1 - X) ^ (n - 1 - k) *
          Real.exp (((k + 1 : ℕ) : ℝ) * φ * s) / (mgfDenom ψ q s) ^ (k + 2)) =
      fixedNMGF φ ψ q X n s) ∧
    (∀ (φ ψ q X : ℝ) (n : ℕ),
      1 ≤ n → 0 < φ → 0 < ψ → 0 < q → 0 < X → X < 1 →
      Filter.Tendsto (fun s : ℝ => s⁻¹ * Real.log (fixedNMGF φ ψ q X n s))
        Filter.atBot (nhds φ)) := by
  constructor
  · intro φ ψ q X s n hn hD
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, fixedNMGF]
      set D := mgfDenom ψ q s
      set z := Real.exp (φ * s)
      have hterm : ∀ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * X ^ k * (1 - X) ^ (m - k) *
            Real.exp (((k + 1 : ℕ) : ℝ) * φ * s) / D ^ (k + 2) =
          (z / D ^ (m + 2)) *
            ((X * z) ^ k * ((1 - X) * D) ^ (m - k) * (Nat.choose m k : ℝ)) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * φ * s) = z * z ^ k := by
          rw [show (((k + 1 : ℕ) : ℝ) * φ * s) = φ * s + (k : ℝ) * (φ * s) by push_cast; ring]
          rw [Real.exp_add, Real.exp_nat_mul]
        have hpow : D ^ (m + 2) = D ^ (k + 2) * D ^ (m - k) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp, mul_pow, mul_pow, hpow]
        field_simp [hD]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbin := add_pow (X * z) ((1 - X) * D) m
      rw [← hbin, add_comm (X * z) ((1 - X) * D)]
      ring
  · intro φ ψ q X n hn hφ hψ hq hX hX1
    have hDlim : Filter.Tendsto (fun s : ℝ => mgfDenom ψ q s) Filter.atBot (nhds (1 + q)) := by
      have h1 : Filter.Tendsto (fun s : ℝ => ψ * s) Filter.atBot Filter.atBot :=
        Filter.Tendsto.const_mul_atBot hψ Filter.tendsto_id
      have h2 : Filter.Tendsto (fun s : ℝ => Real.exp (ψ * s)) Filter.atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 : Filter.Tendsto (fun s : ℝ => 1 + q - q * Real.exp (ψ * s)) Filter.atBot
          (nhds (1 + q - q * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul h2)
      simpa [mgfDenom] using h3
    have hNlim : Filter.Tendsto
        (fun s : ℝ => (1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s))
        Filter.atBot (nhds ((1 - X) * (1 + q))) := by
      have h1 : Filter.Tendsto (fun s : ℝ => φ * s) Filter.atBot Filter.atBot :=
        Filter.Tendsto.const_mul_atBot hφ Filter.tendsto_id
      have h2 : Filter.Tendsto (fun s : ℝ => Real.exp (φ * s)) Filter.atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 : Filter.Tendsto
          (fun s : ℝ => (1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s))
          Filter.atBot (nhds ((1 - X) * (1 + q) + X * 0)) :=
        (tendsto_const_nhds.mul hDlim).add (tendsto_const_nhds.mul h2)
      simpa using h3
    have hlogD : Filter.Tendsto (fun s : ℝ => Real.log (mgfDenom ψ q s))
        Filter.atBot (nhds (Real.log (1 + q))) :=
      (Real.continuousAt_log (by linarith : (1 + q : ℝ) ≠ 0)).tendsto.comp hDlim
    have hlogN : Filter.Tendsto
        (fun s : ℝ => Real.log ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)))
        Filter.atBot (nhds (Real.log ((1 - X) * (1 + q)))) :=
      (Real.continuousAt_log (by nlinarith : (1 - X) * (1 + q) ≠ 0)).tendsto.comp hNlim
    have hbr : Filter.Tendsto
        (fun s : ℝ =>
          ((n - 1 : ℕ) : ℝ) * Real.log ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)) -
            ((n + 1 : ℕ) : ℝ) * Real.log (mgfDenom ψ q s))
        Filter.atBot
        (nhds (((n - 1 : ℕ) : ℝ) * Real.log ((1 - X) * (1 + q)) -
          ((n + 1 : ℕ) : ℝ) * Real.log (1 + q))) :=
      (tendsto_const_nhds.mul hlogN).sub (tendsto_const_nhds.mul hlogD)
    have hmain : Filter.Tendsto
        (fun s : ℝ => φ + s⁻¹ *
          (((n - 1 : ℕ) : ℝ) * Real.log ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)) -
            ((n + 1 : ℕ) : ℝ) * Real.log (mgfDenom ψ q s)))
        Filter.atBot (nhds φ) := by
      have hprod := tendsto_inv_atBot_zero.mul hbr
      simpa using tendsto_const_nhds.add hprod
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with s hs
    have hDpos : 0 < mgfDenom ψ q s := by
      have hψs : ψ * s < 0 := mul_neg_of_pos_of_neg hψ hs
      have hexp : Real.exp (ψ * s) < 1 := Real.exp_lt_one_iff.mpr hψs
      unfold mgfDenom
      nlinarith
    have hNpos : 0 < (1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s) := by
      have h1 : 0 < (1 - X) * mgfDenom ψ q s := mul_pos (by linarith) hDpos
      have h2 : 0 < X * Real.exp (φ * s) := mul_pos hX (Real.exp_pos _)
      linarith
    have hlog : Real.log (fixedNMGF φ ψ q X n s) =
        φ * s + ((n - 1 : ℕ) : ℝ) * Real.log ((1 - X) * mgfDenom ψ q s + X * Real.exp (φ * s)) -
          ((n + 1 : ℕ) : ℝ) * Real.log (mgfDenom ψ q s) := by
      unfold fixedNMGF
      rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hNpos.ne'))
        (pow_ne_zero _ hDpos.ne')]
      rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hNpos.ne')]
      rw [Real.log_exp, Real.log_pow, Real.log_pow]
    rw [hlog]
    have hsne : s ≠ 0 := hs.ne
    field_simp [hsne]
    ring

/-- **Theorem 4(a) Part 2 (Complex Poles of Exact Order `n + 1` & Parameter Recovery — Standalone Palomar Headline, eq. 5.2):**
Complete characterization of complex zeros of `D_t(s)` as `s_k = (log(1 + 1/q) + 2π i k) / ψ`,
exact non-vanishing of `fixedNMGFNumC` and `D_t'(s_k) = -ψ(1 + q) ≠ 0`, unique recovery of `(ψ, q)`
from pole spacing and real part, and explicit recovery of `X` for `n ≥ 2` and `n = 1`. -/
theorem thm_4_a_complex_poles_and_parameter_recovery_proved :
    (∀ (φ ψ q X : ℝ) (n : ℕ) (s : ℂ),
      1 ≤ n → 0 < φ → 0 < ψ → 0 < q → 0 < X → X < 1 →
      (mgfDenomC ψ q s = 0 ↔
        ∃ k : ℤ, s = ((Real.log (1 + 1 / q) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (ψ : ℂ)) ∧
      (mgfDenomC ψ q s = 0 →
        fixedNMGFNumC φ ψ q X n s =
          (X : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * (φ : ℂ) * s) ∧
        fixedNMGFNumC φ ψ q X n s ≠ 0 ∧
        HasDerivAt (mgfDenomC ψ q) (-((ψ : ℂ) * (1 + (q : ℂ)))) s ∧
        -((ψ : ℂ) * (1 + (q : ℂ))) ≠ 0)) ∧
    (∀ (ψ1 q1 ψ2 q2 : ℝ), 0 < ψ1 → 0 < q1 → 0 < ψ2 → 0 < q2 →
      2 * Real.pi / ψ1 = 2 * Real.pi / ψ2 →
      Real.log (1 + 1 / q1) / ψ1 = Real.log (1 + 1 / q2) / ψ2 →
      ψ1 = ψ2 ∧ q1 = q2) ∧
    (∀ (φ ψ q X : ℝ) (n : ℕ), 2 ≤ n → 0 < φ → 0 < ψ → 0 < q →
      (meanMn φ ψ q X n - meanO φ ψ q) / (((n : ℝ) - 1) * meanG φ ψ q) = X) ∧
    (∀ (ψs qs Xs ψt qt Xt : ℝ), 0 < ψs → 0 < qs → 0 < ψt → 0 < qt → 0 < Xt →
      covK1 ψs qs Xs ψt qt Xt / (2 * ψs * (1 + qs) * ψt * qt) = Xs / Xt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ ψ q X n s hn hφ hψ hq hX hX1
    have hψC : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have h1q_pos : 0 < 1 + 1 / q := by positivity
    have hzero_iff : mgfDenomC ψ q s = 0 ↔
        ∃ k : ℤ, s = ((Real.log (1 + 1 / q) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (ψ : ℂ) := by
      have hexp_log : Complex.exp (Real.log (1 + 1 / q) : ℂ) = (1 + (q : ℂ)) / (q : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log h1q_pos]
        push_cast
        field_simp [hqC]
        ring
      constructor
      · intro h0
        have heq : Complex.exp ((ψ : ℂ) * s) = Complex.exp (Real.log (1 + 1 / q) : ℂ) := by
          rw [hexp_log]
          unfold mgfDenomC at h0
          have hmul : (q : ℂ) * Complex.exp ((ψ : ℂ) * s) = 1 + (q : ℂ) := by linear_combination -h0
          rw [eq_div_iff hqC]
          linear_combination hmul
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
        refine ⟨k, ?_⟩
        rw [eq_div_iff hψC]
        linear_combination hk
      · rintro ⟨k, rfl⟩
        have hψs : (ψ : ℂ) * (((Real.log (1 + 1 / q) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (ψ : ℂ)) =
            (Real.log (1 + 1 / q) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hψC]
        unfold mgfDenomC
        rw [hψs, Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩, hexp_log]
        field_simp [hqC]
        ring
    refine ⟨hzero_iff, ?_⟩
    intro h0
    have hnum : fixedNMGFNumC φ ψ q X n s =
        (X : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * (φ : ℂ) * s) := by
      unfold fixedNMGFNumC
      rw [h0, mul_zero, zero_add, mul_pow, ← Complex.exp_nat_mul]
      have hcombine : Complex.exp ((φ : ℂ) * s) * ((X : ℂ) ^ (n - 1) * Complex.exp (((n - 1 : ℕ) : ℂ) * ((φ : ℂ) * s))) =
          (X : ℂ) ^ (n - 1) * (Complex.exp ((φ : ℂ) * s) * Complex.exp (((n - 1 : ℕ) : ℂ) * ((φ : ℂ) * s))) := by ring
      rw [hcombine, ← Complex.exp_add]
      congr 2
      have hn' : (((n - 1 : ℕ) : ℂ) + 1) = (n : ℂ) := by
        exact_mod_cast (Nat.sub_add_cancel hn)
      calc
        (φ : ℂ) * s + ((n - 1 : ℕ) : ℂ) * ((φ : ℂ) * s)
            = (((n - 1 : ℕ) : ℂ) + 1) * ((φ : ℂ) * s) := by ring
        _ = (n : ℂ) * (φ : ℂ) * s := by rw [hn']; ring
    have hnum_ne : fixedNMGFNumC φ ψ q X n s ≠ 0 := by
      rw [hnum]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hX.ne')) (Complex.exp_ne_zero _)
    have hderiv : HasDerivAt (mgfDenomC ψ q) (-((ψ : ℂ) * (1 + (q : ℂ)))) s := by
      have hmul : (q : ℂ) * Complex.exp ((ψ : ℂ) * s) = 1 + (q : ℂ) := by
        unfold mgfDenomC at h0
        linear_combination -h0
      have hd1 : HasDerivAt (fun z : ℂ => (ψ : ℂ) * z) (ψ : ℂ) s := by
        simpa using (hasDerivAt_id s).const_mul (ψ : ℂ)
      have hd2 : HasDerivAt (fun z : ℂ => Complex.exp ((ψ : ℂ) * z))
          (Complex.exp ((ψ : ℂ) * s) * (ψ : ℂ)) s :=
        hd1.cexp
      have hd3 : HasDerivAt (fun z : ℂ => (1 + (q : ℂ)) - (q : ℂ) * Complex.exp ((ψ : ℂ) * z))
          (0 - (q : ℂ) * (Complex.exp ((ψ : ℂ) * s) * (ψ : ℂ))) s :=
        (hasDerivAt_const s (1 + (q : ℂ))).sub (hd2.const_mul (q : ℂ))
      have heq_d : 0 - (q : ℂ) * (Complex.exp ((ψ : ℂ) * s) * (ψ : ℂ)) =
          -((ψ : ℂ) * (1 + (q : ℂ))) := by
        rw [← hmul]
        ring
      rw [heq_d] at hd3
      exact hd3
    have hdne : -((ψ : ℂ) * (1 + (q : ℂ))) ≠ 0 := by
      have h1qC : (1 + (q : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1 + q : ℝ) ≠ 0 by linarith)
      exact neg_ne_zero.mpr (mul_ne_zero hψC h1qC)
    exact ⟨hnum, hnum_ne, hderiv, hdne⟩
  · intro ψ1 q1 ψ2 q2 hψ1 hq1 hψ2 hq2 hsp hre
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hψeq : ψ1 = ψ2 := by
      have h := hsp
      field_simp [hψ1.ne', hψ2.ne'] at h
      nlinarith [Real.pi_pos]
    subst hψeq
    have hlog : Real.log (1 + 1 / q1) = Real.log (1 + 1 / q2) := by
      exact (div_left_inj' hψ1.ne').mp hre
    have h1q : 1 + 1 / q1 = 1 + 1 / q2 := by
      have := congrArg Real.exp hlog
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
    have hqeq : q1 = q2 := by
      have h1 : 1 / q1 = 1 / q2 := by linarith
      field_simp [hq1.ne', hq2.ne'] at h1
      exact h1.symm
    exact ⟨rfl, hqeq⟩
  · intro φ ψ q X n hn hφ hψ hq
    unfold meanMn meanO meanP meanG hiddenProd
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hG : φ + ψ * q ≠ 0 := by positivity
    field_simp [hn1, hG]
    ring
  · intro ψs qs Xs ψt qt Xt hψs hqs hψt hqt hXt
    unfold covK1 covA covT hiddenProd
    field_simp [hψs.ne', (show 1 + qs ≠ 0 by linarith), hψt.ne', hqt.ne', hXt.ne']

/-- **Theorem 4(a) Part 3 (Complete One-Parameter `C`-Family Invariance):**
Replacing `C` by any `C* ∈ (0, 1)` while holding `(X, g, q, q', φ, ψ)` fixed preserves
`L`, `μ λ`, and the conditional hidden death rate `D = μ λ / L` identically. -/
theorem thm_4_a_one_param_C_family_invariance_proved :
    ∀ (C CStar X g q q' : ℝ),
      0 < C → C < 1 → 0 < CStar → CStar < 1 → 0 < X → X ≤ 1 → 0 < g → 0 < q →
      paramLam CStar X g q = paramPulledB CStar X g + paramL X g q ∧
      paramMu CStar X g q q' * paramLam CStar X g q =
        paramMu C X g q q' * paramLam C X g q ∧
      paramMu CStar X g q q' * paramLam CStar X g q / paramL X g q =
        paramMu C X g q q' * paramLam C X g q / paramL X g q ∧
      (CStar ≠ C → paramLam CStar X g q ≠ paramLam C X g q) := by
  intro C CStar X g q q' hC hC1 hCS hCS1 hX hX1 hg hq
  have hdenC : 0 < 1 - C + C * X := by nlinarith
  have hdenCS : 0 < 1 - CStar + CStar * X := by nlinarith
  have hlamC : 0 < paramLam C X g q := by
    unfold paramLam paramPulledB paramL
    positivity
  have hlamCS : 0 < paramLam CStar X g q := by
    unfold paramLam paramPulledB paramL
    positivity
  have hmuLam : paramMu CStar X g q q' * paramLam CStar X g q =
      paramMu C X g q q' * paramLam C X g q := by
    unfold paramMu
    rw [div_mul_cancel₀ _ hlamCS.ne', div_mul_cancel₀ _ hlamC.ne']
  refine ⟨rfl, hmuLam, by rw [hmuLam], ?_⟩
  intro hne heq
  unfold paramLam paramPulledB paramL at heq
  have hbe : CStar * g / (1 - CStar + CStar * X) = C * g / (1 - C + C * X) := by linarith
  have hcross : CStar * g * (1 - C + C * X) = C * g * (1 - CStar + CStar * X) := by
    rwa [div_eq_div_iff hdenCS.ne' hdenC.ne'] at hbe
  have hdiff : (CStar - C) * g = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact hne (sub_eq_zero.mp h0)
  · exact hg.ne' h0

/-- **Theorem 4(b) (Incomplete vs. Complete Living Sampling Dichotomy):**
If `q₀ > 0` (`ρ < 1`), `C ↦ C / (C + q₀)` is strictly increasing on `(0, 1)` and uniquely pins
`C = ρ q₀ / (1 - ρ)`; if `q₀ = 0` (`ρ = 1`), `ρ(C) = 1` for every `C ∈ (0, 1)`. -/
theorem thm_4_b_sampling_dichotomy_proved :
    (∀ (q0 C1 C2 : ℝ), 0 < q0 → 0 < C1 → C1 < C2 → C2 < 1 →
      paramRho C1 q0 < paramRho C2 q0) ∧
    (∀ (C q0 : ℝ), 0 < C → C < 1 → 0 < q0 →
      let ρ := paramRho C q0
      0 < ρ ∧ ρ < 1 ∧ ρ * q0 / (1 - ρ) = C) ∧
    (∀ (C : ℝ), 0 < C → C < 1 → paramRho C 0 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q0 C1 C2 hq0 hC1 hlt hC2
    unfold paramRho
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro C q0 hC hC1 hq0
    dsimp only
    unfold paramRho
    have hden : 0 < C + q0 := by linarith
    have hρpos : 0 < C / (C + q0) := div_pos hC hden
    have hρlt : C / (C + q0) < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨hρpos, hρlt, ?_⟩
    have h1m : 1 - C / (C + q0) = q0 / (C + q0) := by
      field_simp [hden.ne']
      ring
    rw [h1m]
    field_simp [hden.ne', hq0.ne']
  · intro C hC _
    unfold paramRho
    rw [add_zero, div_self hC.ne']

/-- **Theorem 4(c) (Exact Constant-Ratio Swap Subfamily at `ρ = 1` — Standalone Palomar Headline):**
At complete sampling `ρ = 1`, swapping `(λ, μ) ↦ (μ, λ)` preserves `L = λ(1 - p)` on `(0, R)`
if and only if `λ(t) / μ(t) ≡ c` is constant; conversely, for constant ratio `λ = c μ`,
`p* = 1 - c(1 - p)` solves the swapped Riccati equation with `f*/f = 1/c`, `H* = H/c`,
`C* = C/c`, `X* = X`, and `q* = q`. -/
theorem thm_4_c_constant_ratio_swap_iff_proved :
    (∀ (R : ℝ) (lam mu p pStar : ℝ → ℝ), 0 < R →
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
          lam t * (1 - p t) * (H R - H t) / (lam t * p t * (1 - H t))))) := by
  constructor
  · intro R lam mu p pStar hR hIoo
    let f : ℝ → ℝ := fun t => (1 - pStar t) / (1 - p t)
    have hf0 : ∀ t ∈ Set.Ioo 0 R, HasDerivAt f 0 t := by
      intro t ht
      obtain ⟨hlam, hmu, hp0, hp1, hpS0, hpS1, hdp, hdpS, hL⟩ := hIoo t ht
      have h1p : 1 - p t ≠ 0 := by linarith
      have hdnum : HasDerivAt (fun u => 1 - pStar u) (-(pStar t * (mu t * (1 - pStar t) - lam t))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub hdpS
        rwa [zero_sub] at h
      have hdden : HasDerivAt (fun u => 1 - p u) (-(p t * (lam t * (1 - p t) - mu t))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub hdp
        rwa [zero_sub] at h
      have hquot := hdnum.div hdden h1p
      convert hquot using 1
      have hnum0 : -(pStar t * (mu t * (1 - pStar t) - lam t)) * (1 - p t) -
          (1 - pStar t) * -(p t * (lam t * (1 - p t) - mu t)) = 0 := by
        have h1 : lam t * (1 - p t) - mu t * (1 - pStar t) = 0 := sub_eq_zero.mpr hL
        calc
          -(pStar t * (mu t * (1 - pStar t) - lam t)) * (1 - p t) -
              (1 - pStar t) * -(p t * (lam t * (1 - p t) - mu t))
              = -(pStar t * (lam t * (1 - p t) - lam t)) * (1 - p t) +
                (1 - pStar t) * (p t * (mu t * (1 - pStar t) - mu t)) := by
                rw [← hL]
                ring
          _ = p t * pStar t * (lam t * (1 - p t) - mu t * (1 - pStar t)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      rw [hnum0, zero_div]
    have hconst := const_of_hasDerivAt_zero_Ioo hf0
    intro t₁ ht₁ t₂ ht₂
    have heq1 : lam t₁ / mu t₁ = f t₁ := by
      obtain ⟨_, hmu, _, hp1, _, _, _, _, hL⟩ := hIoo t₁ ht₁
      change lam t₁ / mu t₁ = (1 - pStar t₁) / (1 - p t₁)
      rw [div_eq_div_iff hmu.ne' (by linarith)]
      linarith
    have heq2 : lam t₂ / mu t₂ = f t₂ := by
      obtain ⟨_, hmu, _, hp1, _, _, _, _, hL⟩ := hIoo t₂ ht₂
      change lam t₂ / mu t₂ = (1 - pStar t₂) / (1 - p t₂)
      rw [div_eq_div_iff hmu.ne' (by linarith)]
      linarith
    rw [heq1, heq2, hconst t₁ ht₁ t₂ ht₂]
  · intro R c lam mu p H HStar hR hc hp0 hH0 hHS0 pStar hIcc
    have hpS0 : pStar 0 = 1 := by
      show 1 - c * (1 - p 0) = 1
      rw [hp0]; ring
    have hpS_deriv : ∀ t ∈ Set.Icc 0 R,
        HasDerivAt pStar ((mu t - lam t) * pStar t - mu t * (pStar t) ^ 2) t := by
      intro t ht
      obtain ⟨hlam, _, _, _, _, _, hdp, _, _⟩ := hIcc t ht
      have hd : HasDerivAt (fun u => 1 - c * (1 - p u))
          (0 - c * (0 - ((lam t - mu t) * p t - lam t * (p t) ^ 2))) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_const t (1 : ℝ)).sub hdp).const_mul c)
      convert hd using 1
      change (mu t - lam t) * (1 - c * (1 - p t)) - mu t * (1 - c * (1 - p t)) ^ 2 = _
      rw [hlam]
      ring
    have hL_eq : ∀ t ∈ Set.Icc 0 R, mu t * (1 - pStar t) = lam t * (1 - p t) := by
      intro t ht
      obtain ⟨hlam, _⟩ := hIcc t ht
      change mu t * (1 - (1 - c * (1 - p t))) = lam t * (1 - p t)
      rw [hlam]; ring
    let u : ℝ → ℝ := fun t => pStar t * (1 - HStar t) / (p t * (1 - H t))
    have hu0 : ∀ t ∈ Set.Icc 0 R, HasDerivAt u 0 t := by
      intro t ht
      obtain ⟨hlam, hmu, hp, hpS, hH1, hHS1, hdp, hdH, hdHS⟩ := hIcc t ht
      have hdpS := hpS_deriv t ht
      have hden_ne : p t * (1 - H t) ≠ 0 := mul_ne_zero hp.ne' (by linarith)
      have hd1 : HasDerivAt (fun s => pStar s * (1 - HStar s))
          (((mu t - lam t) * pStar t - mu t * (pStar t) ^ 2) * (1 - HStar t) +
            pStar t * -(mu t * pStar t * (1 - HStar t))) t := by
        have h1HS : HasDerivAt (fun s => 1 - HStar s) (-(mu t * pStar t * (1 - HStar t))) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub hdHS
          rwa [zero_sub] at h
        exact hdpS.mul h1HS
      have hd2 : HasDerivAt (fun s => p s * (1 - H s))
          (((lam t - mu t) * p t - lam t * (p t) ^ 2) * (1 - H t) +
            p t * -(lam t * p t * (1 - H t))) t := by
        have h1H : HasDerivAt (fun s => 1 - H s) (-(lam t * p t * (1 - H t))) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub hdH
          rwa [zero_sub] at h
        exact hdp.mul h1H
      have hq := hd1.div hd2 hden_ne
      convert hq using 1
      have hnum0 :
          ((((mu t - lam t) * pStar t - mu t * (pStar t) ^ 2) * (1 - HStar t) +
              pStar t * -(mu t * pStar t * (1 - HStar t))) * (p t * (1 - H t)) -
            (pStar t * (1 - HStar t)) *
              (((lam t - mu t) * p t - lam t * (p t) ^ 2) * (1 - H t) +
                p t * -(lam t * p t * (1 - H t)))) = 0 := by
        change ((((mu t - lam t) * (1 - c * (1 - p t)) - mu t * (1 - c * (1 - p t)) ^ 2) * (1 - HStar t) +
              (1 - c * (1 - p t)) * -(mu t * (1 - c * (1 - p t)) * (1 - HStar t))) * (p t * (1 - H t)) -
            ((1 - c * (1 - p t)) * (1 - HStar t)) *
              (((lam t - mu t) * p t - lam t * (p t) ^ 2) * (1 - H t) +
                p t * -(lam t * p t * (1 - H t)))) = 0
        rw [hlam]
        ring
      rw [hnum0, zero_div]
    have hprod_eq : ∀ t ∈ Set.Icc 0 R, pStar t * (1 - HStar t) = p t * (1 - H t) := by
      intro t ht
      have hval := const_of_hasDerivAt_zero_Icc hu0 t ht
      have hu_at_0 : u 0 = 1 := by
        show pStar 0 * (1 - HStar 0) / (p 0 * (1 - H 0)) = 1
        rw [hpS0, hHS0, hp0, hH0]
        norm_num
      have hden_ne : p t * (1 - H t) ≠ 0 := by
        obtain ⟨_, _, hp, _, hH1, _⟩ := hIcc t ht
        exact mul_ne_zero hp.ne' (by linarith)
      rw [hu_at_0] at hval
      exact (div_eq_one_iff_eq hden_ne).mp hval
    have hHS_eq : ∀ t ∈ Set.Icc 0 R, HStar t = H t / c := by
      let w : ℝ → ℝ := fun t => HStar t - H t / c
      have hw0 : ∀ t ∈ Set.Icc 0 R, HasDerivAt w 0 t := by
        intro t ht
        obtain ⟨hlam, _, _, _, _, _, _, hdH, hdHS⟩ := hIcc t ht
        have hd := hdHS.sub (hdH.div_const c)
        convert hd using 1
        have hpeq := hprod_eq t ht
        rw [hlam]
        have h1 : mu t * pStar t * (1 - HStar t) = mu t * (pStar t * (1 - HStar t)) := by ring
        rw [h1, hpeq]
        field_simp [hc.ne']
        ring
      intro t ht
      have hval := const_of_hasDerivAt_zero_Icc hw0 t ht
      have hw_at_0 : w 0 = 0 := by
        show HStar 0 - H 0 / c = 0
        rw [hHS0, hH0, zero_div, sub_self]
      rw [hw_at_0] at hval
      linarith
    refine ⟨hpS0, ?_, ?_⟩
    · intro t ht
      exact ⟨hpS_deriv t ht, hL_eq t ht, hHS_eq t ht⟩
    · intro hHR
      have hRmem : R ∈ Set.Icc 0 R := ⟨hR.le, le_rfl⟩
      have hHSR : HStar R = H R / c := hHS_eq R hRmem
      refine ⟨hHSR, ?_, ?_⟩
      · intro t ht
        rw [hHSR, hHS_eq t ht]
        field_simp [hc.ne', hHR.ne']
      · intro t ht
        obtain ⟨hlam, hmu, hp, hpS, hH1, hHS1, _⟩ := hIcc t ht
        have hpeq := hprod_eq t ht
        have hden1 : mu t * pStar t * (1 - HStar t) = mu t * (p t * (1 - H t)) := by
          rw [mul_assoc, hpeq]
        have hden2 : lam t * p t * (1 - H t) = c * (mu t * (p t * (1 - H t))) := by
          rw [hlam]; ring
        rw [hden1, hden2, hL_eq t ht, hHSR, hHS_eq t ht]
        have hdne : mu t * (p t * (1 - H t)) ≠ 0 :=
          mul_ne_zero hmu.ne' (mul_ne_zero hp.ne' (by linarith))
        field_simp [hc.ne', hdne]

end UnplacedFossils
