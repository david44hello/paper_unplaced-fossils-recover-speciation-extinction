# Reading the count-free, zero-truncated, fixed-`n` complex-pole, and constant-ratio swap theorem

[UnplacedFossilsTarget.unplaced_fossils_moment_identifiability_poles_and_swap](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the four core unconditional identifiability and classification theorems of Sections 4–5 of [*Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees*](https://doi.org/10.5281/zenodo.25189562). See the [public v1.03 source](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/43ff9b875d6b332967cf247161905c5c254b135a/no_tree_fossil_S027_v1.03.tex) (sole parent `main` `43ff9b875d6b332967cf247161905c5c254b135a`; annotated `v1.03` peels to `40a3d12bdc446120ca0d9ec03ed8612b58e86a85`), Section 4.1 (Theorem 2, Eq. (4.1), lines 270–284), Section 4.2 (Theorem 3(a), lines 292–294 and 312), and Section 5 (Theorem 4(a), Eqs. (5.1)–(5.2), lines 326–335; Theorem 4(c), lines 339–343).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`, `Mathlib.Analysis.Complex.Exponential`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Order.Filter.AtTopBot.Basic`, `Mathlib.Topology.Algebra.InfiniteSum.Basic`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same nine Mathlib public imports and privately imports only the unconditional modules `UnplacedFossils.Proofs.CountFreeAndZeroTruncated` and `UnplacedFossils.Proofs.FixedNAndSwap` (backed by `UnplacedFossils.Defs.Core`).

## Structure of the theorem and proof

1. **Count-free 5-exponential MGF and global `0–8` moment identifiability (`CountFreeAndZeroTruncated`, §4.1, Theorem 2, Eq. (4.1)).**
   - Sums the geometric–Negative-Binomial series (`HasSum`) to `M(s) = (1 - B) e^{φ s} / [D_t(s)(D_t(s) - B e^{φ s})]` and verifies its 5-exponential reciprocal identity `M(s)⁻¹`.
   - Proves exponential-polynomial Vandermonde nonsingularity and Leibniz reciprocal-derivative equivalence, establishing global uniqueness of `(φ, ψ, q, B)` from `iteratedDeriv k M 0` (`0 ≤ k ≤ 8`) across all parameter regimes (`φ > ψ` including `φ = 2 ψ` and zero-constant `q² = B(1 + q)`, `ψ > φ`, and `φ = ψ`) with zero genericity exceptions.
2. **Zero-truncated `24`-moment identifiability with unknown ascertainment (`CountFreeAndZeroTruncated`, §4.2, Theorem 3(a)).**
   - Applies 25-term pair-sum exponential-polynomial Vandermonde independence to `A - (1 - r) A Ã - r Ã = 0` and takes the `s → -∞` minimal-exponent limit to force `r = 1`, proving uniqueness of all five parameters `(φ, ψ, q, B, a)` from the first `24` positive-order zero-truncated moments.
3. **Fixed-`n` binomial–Negative-Binomial MGF, minimal support limit, and order-`(n + 1)` complex poles (`FixedNAndSwap`, §5, Theorem 4(a), Eqs. (5.1)–(5.2)).**
   - Evaluates the finite binomial–NB sum to `M_n(s)`, proves `s⁻¹ log M_n(s) → φ` as `s → -∞`, characterizes the exact complex zero locus `s_k = (log(1 + 1/q) + 2 π i k) / ψ` (`k ∈ ℤ`) with non-vanishing numerator `X^{n - 1} e^{n φ s} ≠ 0` and simple nonzero derivative `-ψ(1 + q) ≠ 0`, and deduces unique `(ψ, q)` recovery from pole spacing and real part.
4. **Complete constant-ratio swap classification at `ρ = 1` (`FixedNAndSwap`, §5, Theorem 4(c)).**
   - Proves forward Riccati ODE rigidity (preserving `λ(1 - p) = μ(1 - p*)` under `λ ↔ μ` forces `(1 - p*) / (1 - p)` to have zero derivative on `(0, R)`, hence constant `λ / μ`) and converse invariance (`λ = c μ` implies `p* = 1 - c(1 - p)` solves the swapped Riccati ODE with `H* = H / c`, `C* = C / c`, and identical `X` and `q`).

## Scope boundary

The underlying continuous-time birth–death–fossil branching-process construction (Lemma 2.2), order-1 congruence families and separated-pair inversion (Theorem 1), four-category zero-truncated tail recurrence and sparse-safe second differences (Theorem 3(b)–(c)), fixed-`n` one-parameter `C`-family sampling dichotomy (Theorem 4(b)), nonparametric minimax risk bounds (Sections 6–7, Theorems 5–7), and numerical/empirical diagnostics (Section 8) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 5 unconditional component declarations in `UnplacedFossils`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 95 / line 191) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 5 proof modules (`UnplacedFossils`, its 3 submodules `Defs.Core`, `Proofs.CountFreeAndZeroTruncated`, `Proofs.FixedNAndSwap`, and `RegistrySolution`; 4 replayed modules and 1 confirmed declaration-free parent `UnplacedFossils`). All 166 requested safe names (166 distinct safe names; 113 private) were covered with 0 missing and 0 skipped unsafe or partial declarations.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (30,868 declarations), `con-leche` (30,871 declarations), `con-ron` (30,871 declarations), and bundled NanoDa (32,419 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `UnplacedFossils_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `bd71ef5aea6856c6532118f913b3c0584137d98f01214c96c654ce22d859537e` (30,871 declaration records, 197,417,583 bytes). Both versions of NanoDa reported 32,419 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`6` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
