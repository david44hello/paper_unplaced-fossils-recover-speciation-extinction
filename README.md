# Unplaced Fossils Recover Ancient Speciation and Extinction Without Family Trees

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.03` (December 14, 2026)  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25189562  
**Hexagon:** https://hexagonmath.org/2612.02027

## Abstract

Living timetrees alone cannot uniquely identify past speciation and extinction rates (Louca and Pennell, 2020), while prior identifiability proofs require reconstructed phylogenies with placed fossils or sequence-inferred hidden births. We prove that under survival-selected founder cohorts of common origin age $R$, phylogenetic trees, node ages, and fossil placements are unnecessary for nonparametric identification of continuous time-varying speciation $\lambda(t)$, extinction $\mu(t)$, living sampling $\rho \in (0, 1]$, and two potentially unequal fossil recording curves $\phi(t), \psi(t)$. First-moment fossil intensities fail across infinite-dimensional congruence classes, whereas separated fossil pairs with a single living-richness bit ($N = 1$ vs. $N > 1$) constructively recover all parameters without third moments. Discarding $N$ entirely—or omitting zero-fossil founders ($F > 0$)—remains identifying, while fixed $N = n$ leaves a one-parameter family that collapses to uniqueness if and only if known $\rho < 1$. Statistically, pointwise minimax risk is $\Theta(m^{-s/(2s+3)})$ at fixed coverage and $\Theta(\min\{1, (m\varepsilon^2)^{-s/(2s+3)}\})$ under sparse recording—holding for extinction even given the full living tree.

## Files

- `no_tree_fossil_S027_v1.03_1cbda540.pdf` — Preprint PDF (`29` pages, `v1.03`)
- `no_tree_fossil_S027_v1.03.tex` — LaTeX source (`v1.03`)
- `figures/` — Standalone vector PDF figures (`fig1_identifiability_landscape_s027.pdf`, `fig2_sparse_gpu_scaling_s027.pdf`, `fig3_minimax_and_truncation_s027.pdf`)
- `no-tree-fossil-replay-v1.tar.gz` — Self-contained reproducibility archive (`12` verified files + `SHA256SUMS`)
- `no_tree_fossil_replay/` — Unpacked analytical verification and branching-simulation suite (`verify_all.py`, Modules 1–6, GPU sparse scaling script, numerical summaries, and `SHA256SUMS`)

## Reproducing the Verifications

```bash
cd no_tree_fossil_replay
sha256sum -c SHA256SUMS
python3 -B verify_all.py
```

See `no_tree_fossil_replay/README.md` for full verification details and GPU simulation reproduction.

## Rights

All rights reserved.
