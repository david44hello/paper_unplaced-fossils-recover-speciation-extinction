# Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Preprint:** [Zenodo DOI 10.5281/zenodo.25189562](https://doi.org/10.5281/zenodo.25189562) | [Hexagon 2612.02027](https://hexagonmath.org/2612.02027)

## Summary

Timetrees of living species cannot by themselves determine past speciation and extinction rates (Louca and Pennell, 2020). Earlier nonparametric identifiability theorems add placed fossils, or hidden births inferred from sequences, to a reconstructed phylogeny. We prove that fossil dates suffice, without any tree. From independent surviving founders of a common age we recover arbitrary positive continuous speciation and extinction rates, the living sampling fraction, and two possibly unequal fossil recording curves. First moments are not enough, but pairs of fossils at separated ages are, together with one bit per founder: whether it has more than one sampled living species. The rates stay identifiable without this bit, and also when founders without fossils are missing. If the number of sampled living species is held fixed, a one-parameter ambiguity remains, and it disappears if and only if the sampling fraction is known and less than one. We also determine the minimax rates of estimation at fixed coverage and under sparse recording.

## Repository Contents

- `unplaced_fossils_recover_speciation_extinction_v3.pdf` — Manuscript (`v3`, 36 pages; MD5 `137c3a8d94e45704fcd684c5b5e07598`)
- `unplaced_fossils_recover_speciation_extinction_v3.tex` — Public LaTeX source (MD5 `a508571fa545f94f2f7cb365b655eaba`)
- `figures/` — Manuscript figures (`fig1_living_trees_vs_fossil_dates_s027.pdf`, `fig2_sparse_gpu_scaling_s027_v3.pdf`, `fig3_minimax_and_truncation_s027_v3.pdf`)
- Formal Lean 4 verification companion: kept under its own tag, at [`tree/v2.01/lean`](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/tree/v2.01/lean)
- `no_tree_fossil_replay/` and `no-tree-fossil-replay-v1.tar.gz` — Reproducible numerical verification and GPU simulation archive

## Formal Verification (Lean, tag `v2.01`)

The following statements from Sections 4–5 of the manuscript are formalized in Lean 4 using only Mathlib definitions:

| Component | Formalized scope |
|---|---|
| Count-free 5-exponential MGF and global 0–8 moment identifiability (§4.1, Theorem 2, Eq. (4.1)) | Geometric–Negative-Binomial `HasSum` to `M(s)` and its 5-exponential reciprocal, plus global uniqueness of $(\phi, \psi, q, B)$ from derivatives of order $0 \le k \le 8$ at $0$ across all parameter regimes with zero genericity exceptions. |
| Zero-truncated 24-moment identifiability (§4.2, Theorem 3(a)) | Uniqueness of all five parameters $(\phi, \psi, q, B, a)$ with unknown ascertainment $a \in (0, 1]$ from the first 24 positive-order zero-truncated moments. |
| Fixed $n$ MGF, minimal support limit, and order $(n+1)$ complex poles (§5, Theorem 4(a), Eqs. (5.1)–(5.2)) | Finite binomial–NB sum for $`M_n(s)`$, minimal support limit $`s^{-1}\log M_n(s) \to \phi`$ ($s \to -\infty$), exact complex pole lattice, and unique $(\psi, q)$ recovery. |
| Two steps of the constant-ratio swap result at $\rho = 1$ (§5, Theorem 4(c)) | If the swap preserves the hidden-daughter rate $\lambda(1 - p)$, then $\lambda / \mu$ is constant on $(0, R)$. If $\lambda / \mu$ is constant, then the swap preserves $X$ and $q$; the positivity of the swapped survival probability and the differential equations and bounds $H, H^* < 1$ are hypotheses. The step from equal occurrence laws to equal hidden-daughter rates is not formalized. |

- Key files: [Statement](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/lean/RegistryChallenge.lean) · [Proof](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/lean/RegistrySolution.lean) · [Guide](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/lean/WHAT_TO_READ.md) · [Claim Map](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/lean/CLAIM_MAP.tsv) · [How to verify](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/lean/README.md)
- The standalone comparison covers `UnplacedFossilsTarget.unplaced_fossils_moment_identifiability_poles_and_swap` (Sections 4–5) together with its 5 unconditional component declarations indexed in the claim map. The underlying continuous-time branching-process construction (Lemma 2.2), order-1 congruence and separated-pair inversion (Theorem 1), tail recurrence and sparse-safe second differences (Theorem 3(b)–(c)), fixed $n$ $C$-family sampling dichotomy (Theorem 4(b)), nonparametric minimax risk bounds (Sections 6–7, Theorems 5–7), and numerical diagnostics (Section 8) remain outside Lean.

## Numerical Replay

```bash
cd no_tree_fossil_replay
sha256sum -c SHA256SUMS
python3 -B verify_all.py
```

See `no_tree_fossil_replay/README.md` for full verification details and GPU simulation reproduction.

## Rights and Licensing

- Manuscript (`unplaced_fossils_recover_speciation_extinction_v3.{pdf,tex}`, `figures/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/v2.01/LICENSE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:33:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
