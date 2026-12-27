# `ramsey-k5-c89b-lean`: `Init`-Only Flag-Algebra Lower Bound for $C_{89b} \ge 15241619 / 10000000000$

Mechanically verified Lean 4.36.0 (`Init`-only, zero Mathlib) formalization proving `C89bRamseyK5.ramsey_k5_lower_bound` in [`Solution.lean`](Solution.lean):

- **Finite-$n$ Lower Bound**: There exists $C_{\mathrm{err}} \in \mathbb{N}$ such that for all $n \ge 8$ and every symmetric 2-edge-colouring $c : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Bool}$,
  $$15241619 \cdot n \cdot \binom{n}{5} \le 10000000000 \cdot n \cdot k_5(c) + C_{\mathrm{err}} \cdot \binom{n}{5}.$$
- **Asymptotic Lower Bound**: For all $a, b \in \mathbb{N}$ with $a \cdot 10000000000 < b \cdot 15241619$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and every symmetric 2-edge-colouring $c$ of $K_n$,
  $$a \cdot \binom{n}{5} \le b \cdot k_5(c),$$
  establishing $C_{89b} \ge 15241619 / 10000000000 = 0.0015241619$.

This strictly improves upon the Palomar-verified `[Du2026-89b]` bound $152415 / 100000000 = 0.00152415$ (`PALOMAR-2026-12-19-000094` v1) by $+119 / 10^{10}$ ($+1.19 \times 10^{-8}$) and crosses $152416 / 100000000$. The underlying raw 8-vertex integer Gram certificate (`certificate/cert_lb8_int.bin`) achieves the exact rational lower bound

$$\frac{12290841790180744297}{8064000000000000000000} = 0.0015241619283458264\ldots$$

## Proof Architecture & Attribution

This repository **extends** G. Du's Palomar-verified `Init`-only Lean 4.36.0 formalization [`math-optimization-problems/c89b-ramsey-multiplicity-k5`](https://github.com/math-optimization-problems/c89b-ramsey-multiplicity-k5/tree/1f54b8781e09a65828e94755485865a29468f08e) (`[Du2026-89b]`, `PALOMAR-2026-12-19-000094` v1, commit `1f54b8781e09a65828e94755485865a29468f08e`, licensed under CC-BY-NC-SA-4.0), reusing its combinatorial core, inductive canonical extension-tree coverage proof (all 6,178 colour-swap-reduced 8-vertex representatives), Kronecker-packed PSD bridge, and bit-packed representative evaluator under CC-BY-NC-SA-4.0:

- **Low-Rank $S = 10^9$ Integer Gram Certificate**: Replaces the certificate matrices with an independent 86-block exact integer Gram factorization ($Q = L L^{\mathsf{T}}$, $S = 10^9$, total rank $1{,}906$: $r = 11$ for $t = 0$, $r = 18$ for $t = 2$, $r \in \{38, 45, 54, 53, 51, 34\}$ for the 6 colour-swap-reduced $t = 4$ blocks plus a zero rank-1 block in the complementary 7th slot, and $r \in [11, 34]$ across the 78 $t = 6$ blocks).
- **72-Bit Raw Packing**: Widens raw packed $Q$ entries from 64 bits to 72 bits (`QBITS = 72`, `QSHIFT = 2^70`) while keeping `QBITS_SYM = 72` (`QSHIFT_SYM = 2^70`) and `QBITS_SYM6 = 80` (`QSHIFT_SYM6 = 2^74`), with `SCALE = 1440000000000000000000` and `TARGET = 122908415616000000000` (`RamseyK5/Cert/PsdAll.lean`).
- **Complete Mechanical Verification**: Every Kronecker PSD check, Schreier–Sims symmetrization chain, canonical extension tree witness, and all 32 shards of 6,178 canonical 8-vertex graphs are verified in the Lean 4.36.0 kernel (`decide +kernel`, zero `native_decide`, zero `ofReduceBool`) and replayed from scratch via `leanchecker --fresh -v Solution`.

See [`REPLAY_SPEC.md`](REPLAY_SPEC.md) for the standalone clean-room binary format and complete mathematical evaluation formula (including exact `canon_deg`/`canon_flag` rules and all 78 $t = 6$ canonical root masks) so an independent replayer can verify `certificate/cert_lb8_int.bin` without reading any author verifier code.

## Scope, Axioms & Measured Footprint

- **Main theorem**: `C89bRamseyK5.ramsey_k5_lower_bound` in [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) verbatim).
- **Dependencies**: Lean 4.36.0 `Init` only (zero external packages).
- **Axioms** (enforced by `#guard_msgs` in [`AxiomAudit.lean`](AxiomAudit.lean)):
  ```text
  'C89bRamseyK5.ramsey_k5_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`. The sole placeholder `sorry` is at `Challenge.lean:69` (outside the `Solution.lean` import closure). Zero `native_decide`, `unsafe`, `partial`, or `extern` anywhere.
- **Measured local workstation footprint** (AMD Ryzen 7 3800X 8C/16T, 31.9 GiB RAM, Windows 10, `leanprover/lean4:v4.36.0`):
  - `lake --wfail build Solution`: `exit 0` (`518` jobs, `0` warnings, `1h 33m 58s`, ~`400–800 MiB`/lane).
  - `lake build Challenge`: `exit 0` (`1.3s`).
  - `lake env lean AxiomAudit.lean`: `exit 0`.
  - `lake env leanchecker --fresh -v Solution`: `exit 0` (`3h 12m 58s`, `2.66 GiB` peak working set).
  - `verify_lb8_int128.cpp` (all `6,178` graphs, `__int128` + CRT): `exit 0` (`0.45s`).
  - `verify_lb8_exact.py` (pure-Python `int`/`Fraction` cross-check + `2/2` negative controls): `exit 0` (`< 2s`).
  - Repo footprint: `260` `.lean` files, max `1,516` physical lines/file (`< 10,000`), `68.4 MiB` total payload (`< 500 MiB`), LF-only.

### Key Pinned SHA-256 Digests

| File | SHA-256 |
|---|---|
| `certificate/cert_lb8_int.bin` | `47d8623d3d7a52143c280b080eeca56d6165cd96bfabccb7f67112a6bf38dd08` |
| `certificate/verify_lb8_int128.cpp` | `604c43cede4fc7e12f45f5f1eadfe53942662bd0cb594c3ddfabea9bdcf3db1a` |
| `certificate/verify_lb8_exact.py` | `541920ecfe1ef4b04e6369d7f14f2fd07a5ff3ef05b3ca5576208e38bc728f11` |
| `Solution.lean` | `014911d0ddccd2f9c5f85b71adea7e90e13c0223117e9dc1721c276e9ea9b313` |
| `Challenge.lean` | `9a07241725bd3b9749f8a59798efe7e4087a55b198f2204a19d60a9e6604d85f` |

Full checksums for all `274` payload files are listed in [`SHA256SUMS.txt`](SHA256SUMS.txt).

### Build and Verify

```bash
sha256sum -c SHA256SUMS.txt
lake --wfail build Solution
lake build Challenge
lake env lean AxiomAudit.lean
lake env leanchecker --fresh -v Solution
g++ -O3 -std=c++17 -fopenmp certificate/verify_lb8_int128.cpp -o /tmp/verify_lb8_int128 && /tmp/verify_lb8_int128 certificate/cert_lb8_int.bin
uv run python -B -W error certificate/verify_lb8_exact.py
```

## Prior Literature

- **Razborov (2007)**, *Flag algebras*, J. Symbolic Logic 72 (4), 1239–1282, [`doi:10.2178/jsl/1203350785`](https://doi.org/10.2178/jsl/1203350785).
- **Parczyk, Pokutta, Spiegel, Szabó (2025, online 2024)**, *New Ramsey multiplicity bounds and search heuristics*, Found. Comput. Math. 25, 1777–1814, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6) (companion data [`doi:10.5281/zenodo.6364588`](https://doi.org/10.5281/zenodo.6364588)), establishing $0.001524 < c_5 < 0.001708$.
- **G. Du (2026)**, [`c89b-ramsey-multiplicity-k5`](https://github.com/math-optimization-problems/c89b-ramsey-multiplicity-k5/tree/1f54b8781e09a65828e94755485865a29468f08e), `Init`-only Lean 4.36.0 formalization of $C_{89b} \ge 152415 / 100000000 = 0.00152415$ (`[Du2026-89b]`, `PALOMAR-2026-12-19-000094` v1).
- **Optimization Problems Ledger**: [Constant 89b](https://teorth.github.io/optimizationproblems/constants/89b.html).

## AI Assistance Disclosure

Prepared by Felix Kamieth with AI assistance (Google DeepMind Antigravity / Gemini) for the 8-vertex SDP certificate synthesis, exact integer rounding, 72-bit Lean 4.36.0 packing adaptation of G. Du's harness, clean-room documentation, and independent pre-submission red-team auditing. Every proof claim is mechanically verified end-to-end by Lean 4.36.0 (`lake --wfail build Solution`, `AxiomAudit.lean`, `leanchecker --fresh -v Solution`) and exact zero-float C++/Python verifiers.

## License

Adapted from G. Du's `c89b-ramsey-multiplicity-k5` (`Copyright (c) 2026 G. Du`) with an independent $S = 10^9$ certificate and 72-bit formalization extension by Felix Kamieth (`Copyright (c) 2026 Felix Kamieth`). Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
