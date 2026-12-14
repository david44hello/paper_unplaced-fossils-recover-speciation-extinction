# Count-free 8-moment identifiability, zero-truncated 24-moment identifiability, fixed-`n` complex pole structure, and complete constant-ratio swap classification for unplaced fossil archives

The [single compared theorem](RegistryChallenge.lean) proves the count-free 5-exponential MGF closed form and global `0–8` moment identifiability with zero genericity exceptions (§4.1, Theorem 2, Eq. (4.1)), zero-truncated `24`-moment identifiability with unknown ascertainment (§4.2, Theorem 3(a)), the fixed-`n` binomial–Negative-Binomial MGF, minimal support limit `φ`, and exact order-`(n + 1)` complex pole lattice (§5, Theorem 4(a), Eqs. (5.1)–(5.2)), and the complete constant-ratio swap classification at complete living sampling `ρ = 1` (§5, Theorem 4(c)), formalizing the four core unconditional identifiability and classification theorems of [*Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees*](https://doi.org/10.5281/zenodo.25189562) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `UnplacedFossils.Proofs.CountFreeAndZeroTruncated` and `UnplacedFossils.Proofs.FixedNAndSwap` (backed by `UnplacedFossils.Defs.Core`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [6 mapped declarations](CLAIM_MAP.tsv). The underlying continuous-time branching construction (Lemma 2.2), order-1 congruence and separated-pair inversion (Theorem 1), tail recurrence and sparse-safe second differences (Theorem 3(b)–(c)), fixed-`n` `C`-family sampling dichotomy (Theorem 4(b)), nonparametric minimax risk bounds (Sections 6–7, Theorems 5–7), and numerical diagnostics (Section 8) remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 6 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
