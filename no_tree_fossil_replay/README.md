# Tree-Free Fossil Diversification Identification — Companion Verification & Replay Archive

This self-contained archive provides deterministic high-precision residual checks of selected analytical identities, seeded forward-branching Monte Carlo diagnostics, negative/tamper controls, and saved GPU and Paleobiology Database (PBDB) descriptive summaries accompanying the manuscript on tree-free nonparametric identification of speciation, extinction, sampling, and unequal fossil recording rates.

## Contents

- `verify_all.py`: Master runner supporting `--mode all` (runs Modules 1–6 and all 6 negative/tamper controls), `--mode tamper` (runs negative/tamper controls only), `--workers N` (or environment variable `REPLAY_WORKERS`), `--m-mc M`, and `--out <path.json>` (strict RFC-8259 JSON via `allow_nan=False`).
- `mod1_pairs_and_order_threshold.py`: 60-digit `mpmath` residual spot-checks of Order-1 failure (smooth $X$-bump and all-$n$ scaling twins $q \mapsto kq, \psi \mapsto \psi/k$), the affine pair-covariance identity $K_n(s,t) = K_1(s,t) + (n-1)\Delta(s,t)$, 1-bit $\Delta$ recovery, complete pair-only nonparametric inversion for both incomplete ($\rho < 1$) and complete ($\rho = 1$) present sampling with unequal $(\phi, \psi)$, the $\rho < 1$ present-calibrated shortcut, and the equal-rate closed form $\phi = \psi = \sqrt{O^2 - 4b_0}$.
- `mod2_count_free_mgf.py`: 60-digit `mpmath` residual spot-checks of the count-free ($N > 0$ survival only) 5-exponential reciprocal intensity MGF $(1-B)/M(s)$ against the direct geometric–negative-binomial sum (with explicit geometric tail remainder $< 10^{-56}$), plus Prony/Hankel recovery from moments of orders $0\dots 8$ across five exponent/collision regimes (including $\phi = 2\psi$, the zero-constant collision $\phi = 2\psi, q = 1/2, B = 1/6$, $\psi > \phi$, and $\phi = \psi$).
- `mod3_zero_truncation.py`: 60-digit `mpmath` residual spot-checks of zero-truncated fossil archives ($F > 0$): backward Riccati ODE for hidden-immigrant fossil-presence probability $h(t)$ cross-checked against $1 - G(1,t)/(1-p(t))$, two-exponential richness tail $S_j = A_0 C^j - B_0 d^j$ ($S_0 S_2 - S_1^2 < 0$) and 4-category recovery, the sparse-safe second-difference law ($C$ quadratic and $V_3 - 2V_2 + V_1 = 2a(U_2-U_1)_A(U_2-U_1)_B$ at $\varepsilon = 10^{-4}$), raw-moment unbiasing versus biased centered-covariance rescaling, and the zero-truncated date-only MGF identity.
- `mod4_fixed_n_poles_and_twins.py`: 60-digit `mpmath` residual spot-checks of fixed-$n$ intensity MGFs $M_n(s)$ ($n=1,2,3,5$), exact order-$(n+1)$ meromorphic poles at $s_k = [\log(1+1/q)+2\pi i k]/\psi$, exact zero-derivative $C$-family twins ($g = f/C, \mu^* = \mu\lambda/\lambda^*$) illustrating the $\rho < 1$ vs. $\rho = 1$ dichotomy, and reduction to the constant-ratio birth–death swap at $C^* = C/\alpha$.
- `mod5_minimax_commutator_and_sparse.py`: 50-digit `mpmath` residual spot-checks of the clock-perturbation commutator identity $\partial_\theta J = \sum_i d(x_i) F(x_i)[Q,D]G(x_i) - \int_0^R d(x) F(x)[Q,D]G(x)\,dx$ on truncated birth–death generators, Karlin total positivity of killed transition matrices (all $2\times 2$ minors $\ge 0$, monotone likelihood ratio $F_j/F^0_j$), and the sparse-record normalized falling-factorial triangular ODE $(\partial_x + G)P_j = -jrP_j + j(j-1+2V)rP_{j-1}$ with exact $k$-independence and product-moment derivative bounds ($\partial_\theta M_0 = \partial_\theta M_1 = 0$).
- `mod6_forward_mc_suite.py`: Seeded continuous-time forward birth–death–fossil branching Monte Carlo using a fixed 32-shard layout (so all numerical check fields are bit-for-bit identical across `--workers`; `runtime_sec` and `workers` metadata vary with run environment). Evaluates equal-rate ($\phi \equiv \psi$) fixed-band plug-in pair-only vs. skewness diagnostics, zero-truncated retained-moment goodness-of-fit and raw-moment unbiasing, all-$n$ scaling twins, fixed-$n$ $C$-twins, and stress tests (dating jitter, heterogeneous founder ages, near-zero hidden recovery).
- `gpu_sparse_and_truncation.py`: Standalone PyTorch CUDA (CPU fallback) discretized conditional Markov Monte Carlo script ($dx = 0.005$, $4{,}000{,}000$ independent founders across $\varepsilon \in \{1.0, 0.5, 0.25, 0.1\}$) evaluating equal-rate ($\phi \equiv \psi$) fixed-band plug-in pair-only vs. skewness recovery as a function of $m\varepsilon^2$ (not minimax extinction RMSE) alongside tail-recurrence vs. sparse second-difference zero-truncation diagnostics.
- `results/`: Saved strict-JSON summaries (`summary_w16.json`, `gpu_sparse_v2_summary.json`, `pbdb_compatibility_audit.json`).
- `SHA256SUMS`: Cryptographic SHA-256 manifest of every file in this archive.

## Requirements

- Python 3.10+ with **`numpy >= 2.0`** (required for `np.trapezoid`), `scipy`, and `mpmath` (`torch` optional for running `gpu_sparse_and_truncation.py`).

## Verification Commands

```bash
sha256sum -c SHA256SUMS
python3 verify_all.py --mode all --workers 4 --out replay_check.json
python3 verify_all.py --mode tamper
```

Expected runtime: ~70–120 seconds on 4–16 CPU threads (`verify_all.py --mode all`); ~4–10 seconds for `--mode tamper` (includes `mod3` checks). All six modules and all six negative/tamper controls must report `PASS=True` / `ALL_PASSED=True` and exit with status `0`.
