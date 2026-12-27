# Clean-Room Replay Specification — Constant 89b (`C_89b >= 15241619 / 10000000000`)

This document is a **standalone clean-room specification** for independently verifying the exact 8-vertex flag-algebra lower bound on the Ramsey multiplicity constant of $K_5$:

$$C_{89b} \ge \frac{15241619}{10000000000} = 0.0015241619.$$

An independent replayer given **only** this document and `certificate/cert_lb8_int.bin` can implement an exact zero-float verifier from scratch without reading or running any author-supplied verifier code.

---

## 1. Exact Rational Bounds & Margins

| Quantity | Exact Rational / Integer Value | Decimal (15 digits) |
|---|---|---|
| Raw 8-vertex certificate lower bound (`cert_lb8_int.bin`) | `12290841790180744297 / 8064000000000000000000` (`= 122908417901807442970 / 80640000000000000000000`) | `0.001524161928345...` |
| Mechanically proved Lean bound (`C89bRamseyK5.ramsey_k5_lower_bound`) | `15241619 / 10000000000` | `0.001524161900000` |
| Standing Palomar-verified bound `[Du2026-89b]` (`PALOMAR-2026-12-19-000094` v1) | `152415 / 100000000` (`= 30483 / 20000000`) | `0.001524150000000` |
| Proved Lean margin over `[Du2026-89b]` | `119 / 10000000000` | `+0.000000011900000` |
| Raw certificate margin over `[Du2026-89b]` | `96190180744297 / 8064000000000000000000` | `+0.000000011928345...` |
| Proved Lean margin above `152416 / 100000000` | `19 / 10000000000` | `+0.000000001900000` |
| Known upper bound `[Nutz2026]` (sanity check) | `62996970773869175491 / 38208246329257435856896` | `0.001648779434444...` |

- Global minimum integer slack across all `6,178` colour-swap-reduced canonical 8-vertex graphs:
  - `min_slack = 122908417901807442970` (achieved at `mask = 189845536`, `gi = 1104` in `canon8` order / isomorphic representative `g_c = 91820544` in Lean's `canon8List`, with `k_5 = 0`).
  - `TARGET = 122908415616000000000` (exact integer `15241619 * 56 * SCALE / 10000000000`, zero remainder).
  - Exact integer safety margin above `TARGET`: `+2,285,807,442,970`.

---

## 2. Binary Format of `certificate/cert_lb8_int.bin`

All integers are little-endian two's complement (`struct` format `<`). Total file size is exactly `1,437,572` bytes with no trailing bytes.

1. **File header (12 bytes, `<qi`)**:
   - `scale_S : int64` = `1000000000` ($10^9$)
   - `nt8 : int32` = `86` (number of flag-algebra types across root sizes $t \in \{0, 2, 4, 6\}$ after isomorphism and colour-swap reduction)
2. **86 sequential blocks (`b = 0 .. 85`)**:
   - Block header (8 bytes, `<ii`):
     - `d : int32` — number of flags for this type (`11` for $t=0$; `120` for $t=2$; `272` for $t=4$; `64` for $t=6$)
     - `r : int32` — low-rank Gram factor width (`1 <= r <= d`; total rank across all 86 blocks is `1,906`)
   - Block payload (`8 * d * r` bytes, `<{d*r}q`):
     - Row-major signed `int64` matrix $L^{(b)} \in \mathbb{Z}^{d \times r}$, with entry $(i, k)$ at index `i * r + k`.
     - Exact integer Gram matrix $Q^{(b)} = L^{(b)} (L^{(b)})^{\mathsf{T}} \in \mathbb{Z}^{d \times d}$, i.e., $Q^{(b)}_{ij} = \sum_{k=0}^{r-1} L^{(b)}_{ik} L^{(b)}_{jk}$, guaranteed positive semidefinite over $\mathbb{Q}$.

---

## 3. Exact Clean-Room Combinatorial Conventions & Evaluation Formula

### 3.1 Graph Bitmask Encoding, Complement, and Pullback Permutation Action

An $n$-vertex undirected 2-edge-coloured graph (colour `0` or `1` on each unordered pair) is encoded as an unsigned $\binom{n}{2}$-bit integer $g$ using triangular bit indexing:

$$\mathrm{edgeBit}(i, j) = \frac{j(j - 1)}{2} + i \qquad (0 \le i < j < n),$$

with symmetric lookup $\mathrm{EIDX}[i][j] = \mathrm{EIDX}[j][i] = \mathrm{edgeBit}(\min(i, j), \max(i, j))$ for $i \neq j$.

- **Colour complement:** $\mathrm{comp}(g, n) = \left(2^{\binom{n}{2}} - 1\right) \oplus g$.
- **Pullback permutation action** for a bijection $p : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$:

$$\mathrm{perm\_g}(g, n, p) \text{ has edge } (i, j) \iff g \text{ has edge } (p[i], p[j]) \quad (0 \le i < j < n).$$

(Note: this is **pullback** `h[i, j] = g[p[i], p[j]]`, not pushforward `h[p[i], p[j]] = g[i, j]`.)

### 3.2 Canonicalization Rules (`canon_deg` for Roots/8-Vertex Graphs vs `canon_flag` for Flags)

Two distinct canonicalizers are used and MUST NOT be conflated:

1. **Degree-bucket canonicalizer `canon_deg(g, n)`** (used for $t$-vertex roots and 8-vertex graphs):
   - Compute vertex degrees $\deg[i] = |\{j \neq i : g_{ij} = 1\}|$ for $0 \le i < n$.
   - For each vertex $i$, compute 2-step neighbour degree invariants
     $$s_1[i] = \sum_{j : g_{ij} = 1} \deg[j], \qquad s_2[i] = \sum_{j : g_{ij} = 1} \deg[j]^2,$$
     and bucket colour key
     $$\mathrm{col}[i] = (\deg[i] \ll 16) \;\big|\; (s_1[i] \ll 8) \;\big|\; (s_2[i] \mathbin{\&} 255).$$
     *(Note the 8-bit truncation `s2 & 255` modulo 256, which can wrap when $n = 8$ since $\max s_2 = 7 \cdot 7^2 = 343$.)*
   - Partition $\{0, \dots, n-1\}$ into buckets of equal $\mathrm{col}[v]$, ordered strictly ascending by $\mathrm{col}$ key.
   - Return $\min_{p} \mathrm{perm\_g}(g, n, p)$ over all permutations $p = \pi_0 \,\|\, \pi_1 \,\|\, \dots \,\|\, \pi_{k-1}$ formed by concatenating a permutation $\pi_c$ of each bucket $B_c$ in ascending $\mathrm{col}$ order (so pullback $p$ maps each contiguous slot range onto its corresponding bucket $B_c$, permuting vertices **only within equal-colour buckets**, NOT across distinct colour buckets).
   - For any $n$-vertex graph $g$, its colour-swap-reduced canonical representative is $\min(\mathrm{canon\_deg}(g, n),\; \mathrm{canon\_deg}(\mathrm{comp}(g, n), n))$.

2. **Flag canonicalizer `canon_flag(g, t, m)`** (used for $m$-vertex flags with $t$ labeled root vertices):
   - **Vertex layout:** labeled root vertices occupy indices `0 .. t-1`; unlabeled vertices occupy indices `t .. m-1`.
   - Return $\min_{\pi \in S_{\{t, \dots, m-1\}}} \mathrm{perm\_g}(g, m, [0, 1, \dots, t-1] + \pi)$, minimizing globally over all $(m - t)!$ permutations of the unlabeled vertices while fixing `0 .. t-1` pointwise.

### 3.3 Exact Block Ordering (`b = 0 .. 85`) & Complete Root Mask Inventory

Blocks are ordered by increasing $t \in \{0, 2, 4, 6\}$ ($m = (8 + t) / 2$), and within each $t$ by strictly ascending colour-swap-reduced canonical root mask `r` (under `canon_deg`). Within each block $b$ of type $(t, m, r)$, the $d$ flags are the distinct values of `canon_flag(r | (em << re), t, m)` over all $0 \le \mathrm{em} < 2^{\binom{m}{2} - \binom{t}{2}}$ (where $\mathrm{re} = \binom{t}{2}$), sorted strictly ascending as integers and indexed `0 .. d-1`:

- **Block `0` ($t = 0, m = 4$):** 1 type, root mask `0`, $d = 11$, $r = 11$, $\max |L| = 9{,}938$.
- **Block `1` ($t = 2, m = 5$):** 1 type, root mask `0` (edge `(0,1)` has colour `0`), $d = 120$, $r = 18$, $\max |L| = 833{,}797{,}272$.
- **Blocks `2..7` ($t = 4, m = 6$):** 6 colour-swap-reduced types, $d = 272$, $r \in \{38, 45, 54, 53, 51, 34\}$, $\max |L| \le 6{,}884{,}183{,}791$, with exact `canon_deg` root masks:
  ```text
  b=2..7 (6 roots): [0, 12, 32, 44, 48, 52]
  ```
  *(Note: `44` is the self-complementary path $P_4$; the complement of `52` is `56` in Lean's 7-slot $t=4$ layout, which is assigned an all-zero rank-1 block in Lean.)*
- **Blocks `8..85` ($t = 6, m = 7$):** 78 colour-swap-reduced types (since $\binom{6}{2} = 15$ is odd, all 156 6-vertex isomorphism classes pair into 78 complementary pairs), $d = 64$ (for $t = 6$, $m - t = 1$, so `canon_flag` is the identity and flag index `pat` in `0..63` equals bitmask `r | (pat << 15)` where bit $i$ of `pat` is the edge colour between root vertex $i$ and vertex `6`), $r \in [11, 34]$, $\sum r = 1{,}602$, $\max |L| \le 28{,}637{,}382{,}576$, with exact `canon_deg` root masks in block order `b = 8 .. 85`:
  ```text
  b= 8..17: [0, 1184, 3440, 3840, 3873, 4608, 6816, 13056, 13057, 14164]
  b=18..27: [14208, 14209, 14220, 15232, 15265, 16256, 16320, 16352, 16384, 20224]
  b=28..37: [20992, 20993, 21004, 22176, 23048, 24176, 24576, 24580, 24736, 25088]
  b=38..47: [25092, 25094, 25764, 26032, 26272, 26912, 27048, 27392, 27395, 27396]
  b=48..57: [27404, 27936, 28448, 28452, 28672, 28673, 28752, 28800, 28818, 28833]
  b=58..67: [28896, 29184, 29185, 29188, 29314, 29440, 29452, 29456, 29460, 29472]
  b=68..77: [30340, 30484, 30592, 30720, 30784, 30880, 31152, 31232, 31234, 31296]
  b=78..85: [31392, 31488, 31496, 31520, 31616, 31648, 31664, 31668]
  ```

*Cross-reference note for Lean auditing:* Lean's `RamseyK5/Cert/Psd*.lean` modules store the exact same 86 PSD Gram matrices (plus zero slot `b4_6`) with flag row/column indices permuted from `cert_lb8_int.bin`'s `canon_flag` order into G. Du's `lut4Fn` / `lut23Fn` / `lut42Fn` lookup order, and with the 78 $t=6$ roots permuted/flipped to match G. Du's `rootMask6Fn 0..77`.

### 3.4 Exact Evaluation Formula `sym_8(certF)(g)` & Slack Inequality

Let $g_8$ be any 8-vertex 2-edge-coloured graph, let $k_5(g_8) \in \{0, \dots, 56\}$ be the number of monochromatic $K_5$ subgraphs of $g_8$, and let `S = scale_S = 10^9`. Define the exact integer sum $\mathrm{sym}_8(\mathrm{certF})(g_8) = T_{024}(g_8) + T_6(g_8)$ as follows:

1. **Terms $t \in \{0, 2, 4\}$ (`T_{024}`):** Sum over **both colour flips** `fl ∈ {0, 1}`, setting $g = g_8$ (`fl = 0`) and $g = \mathrm{comp}(g_8, 8)$ (`fl = 1`), with symmetric adjacency matrix `adj[u][v] ∈ {0, 1}` ($u \neq v$):
   - **$t = 0$ (weight $576 = (4!)^2$):** Sum $Q^{(0)}[\mathrm{id}_0(g[A])][\mathrm{id}_0(g[B])]$ over all $\binom{8}{4} = 70$ ordered splits $(A, B)$ of $\{0,\dots,7\}$ into disjoint 4-sets, and multiply by `576`.
   - **$t = 2$ (weight $36 = (3!)^2$):** Sum over all $8 \cdot 7 = 56$ ordered pairs $(r_0, r_1)$ of distinct vertices with `adj[r_0][r_1] == 0` (the root mask of block `1`), and all $\binom{6}{3} = 20$ ordered splits $(A, B)$ of $\{0,\dots,7\} \setminus \{r_0, r_1\}$ into disjoint 3-sets, accumulating $Q^{(1)}[\mathrm{id}_1(g[r_0, r_1, A])][\mathrm{id}_1(g[r_0, r_1, B])]$, and multiply by `36`.
   - **$t = 4$ (weight $4 = (2!)^2$):** Sum over all $8 \cdot 7 \cdot 6 \cdot 5 = 1680$ ordered 4-tuples $(r_0, r_1, r_2, r_3)$ of distinct vertices. Form the 6-bit induced mask `rm` on $(r_0, r_1, r_2, r_3)$:
     $$\mathrm{rm} = a_{01} + 2 a_{02} + 4 a_{12} + 8 a_{03} + 16 a_{13} + 32 a_{23}, \quad a_{ij} = \mathrm{adj}[r_i][r_j].$$
     If `rm` exactly matches the canonical root mask of some block $b \in \{2, \dots, 7\}$, sum $Q^{(b)}[\mathrm{id}_b(g[r_0, r_1, r_2, r_3, A])][\mathrm{id}_b(g[r_0, r_1, r_2, r_3, B])]$ over all $\binom{4}{2} = 6$ ordered splits $(A, B)$ of the remaining 4 vertices into disjoint 2-sets, and multiply by `4`. *(Because the outer loop sums both `fl = 0` and `fl = 1`, self-complementary $P_4$ at `rm = 44` is counted under both colourings, matching the exact double-counting normalization of $S_8$ averaging.)*

2. **Terms $t = 6$ (`T_6`, weight $1 = (1!)^2$):** Single pass (`fl_outer = 0`, using $g_8$ directly, NOT summed twice):
   - Loop over all $\binom{8}{2} = 28$ unordered pairs $\{a, b\} \subset \{0, \dots, 7\}$ with $a < b$, letting `rv` be the 6 remaining vertices in ascending order and `hm` be the 15-bit induced graph on `rv`.
   - Compute $c_1 = \mathrm{canon\_deg}(\mathrm{hm}, 6)$, $\mathrm{hc} = \mathrm{comp}(\mathrm{hm}, 6)$, $c_2 = \mathrm{canon\_deg}(\mathrm{hc}, 6)$. Set `fl = 1` if $c_2 < c_1$ else `0`; `(tgt, src) = (c_2, hc)` if `fl == 1` else `(c_1, hm)`.
   - Look up block $b \in \{8, \dots, 85\}$ with canonical root mask `tgt`. Find any pullback isomorphism $\pi_6 \in S_6$ such that $\mathrm{perm\_g}(\mathrm{src}, 6, \pi_6) = \mathrm{tgt}$, set `bv[i] = rv[pi_6[i]]`, and define 6-bit attachment vectors `ar[i] = adj[bv[i]][a] ^ fl`, `br[i] = adj[bv[i]][b] ^ fl` ($0 \le i < 6$).
   - Sum over every automorphism $\alpha \in \mathrm{Aut}(\mathrm{tgt}) = \{\alpha \in S_6 : \mathrm{perm\_g}(\mathrm{tgt}, 6, \alpha) = \mathrm{tgt}\}$:
     $$\mathrm{pa} = \sum_{i=0}^{5} \mathrm{ar}[\alpha[i]] \cdot 2^i, \qquad \mathrm{pb} = \sum_{i=0}^{5} \mathrm{br}[\alpha[i]] \cdot 2^i,$$
     accumulating $Q^{(b)}[\mathrm{pa}][\mathrm{pb}] + Q^{(b)}[\mathrm{pb}][\mathrm{pa}]$ into $T_6(g_8)$.

3. **Exact integer slack & bound:**
   For every one of the `6,178` colour-swap-reduced canonical 8-vertex graphs $g_8$ (representing all `12,346` 8-vertex isomorphism classes and all $2^{28} = 268{,}435{,}456$ labeled 8-vertex 2-colourings),

   $$\mathrm{slack}(g_8) \;=\; 1440 \cdot k_5(g_8) \cdot S^2 \;-\; \mathrm{sym}_8(\mathrm{certF})(g_8).$$

   Dividing by $\mathrm{DENOM} = 56 \cdot 1440 \cdot S^2 = 80{,}640 \cdot 10^{18} = 80640000000000000000000$ (where $56 = \binom{8}{5}$ and $8! / 28 = 1440$) yields the exact rational Ramsey multiplicity lower bound

   $$C_{89b} \;\ge\; \frac{\min_{g_8} \mathrm{slack}(g_8)}{80{,}640 \cdot S^2} \;=\; \frac{122908417901807442970}{80640000000000000000000} \;=\; \frac{12290841790180744297}{8064000000000000000000} \;>\; \frac{15241619}{10000000000}.$$

---

## 4. Lean 4.36.0 Certificate Parameters

| Parameter | Exact Value | Purpose |
|---|---|---|
| `SCALE` | `1440000000000000000000` (`1440 * 10^18`) | 8-vertex $k_5$ scaling constant |
| `TARGET` | `122908415616000000000` | Exact target (`15241619 * 56 * SCALE / 10^10`) |
| `QBITS` | `72` | Raw packed $Q$ cell width (bits) |
| `QSHIFT` | `1180591620717411303424` (`2^70`) | Raw packed $Q$ unsigned offset |
| `QBITS_SYM` | `72` | Symmetrized $Q_2, Q_4$ cell width (bits) |
| `QSHIFT_SYM` | `1180591620717411303424` (`2^70`) | Symmetrized $Q_2, Q_4$ unsigned offset |
| `QBITS_SYM6` | `80` | Symmetrized $Q_6$ cell width (bits) |
| `QSHIFT_SYM6` | `18889465931478580854784` (`2^74`) | Symmetrized $Q_6$ unsigned offset |
| `errTotal` | `1572485653453848958560536` | Exact overlap error constant (`PsdAll.lean`) |
| `C_err` (instantiated) | `8 * 10000000000 * 80640 * errTotal` | Finite-$n$ $O(1/n)$ error witness in `Master.lean` |

Exact entry ranges across all 87 blocks and all Schreier–Sims intermediate steps:
- Raw $Q$ entries: `[-457115504291353451478, 1251132688074375397577]` (strictly inside `[-2^70, 2^72 - 2^70)`).
- Symmetrized $Q_2, Q_4$ (all intermediate + final steps): `[-104317933900699028052, 297579459463354214488]` (strictly inside `[-2^70, 2^72 - 2^70)`).
- Symmetrized $Q_6$ (all intermediate + final steps): `[-1455994326225537568540, 2724697185087538902900]` (strictly inside `[-2^74, 2^80 - 2^74)`).

---

## 5. Pinned SHA-256 Digests

| File | Size (bytes) | SHA-256 |
|---|---|---|
| `certificate/cert_lb8_int.bin` | `1,437,572` | `47d8623d3d7a52143c280b080eeca56d6165cd96bfabccb7f67112a6bf38dd08` |
| `certificate/verify_lb8_exact.py` | `15,755` | `541920ecfe1ef4b04e6369d7f14f2fd07a5ff3ef05b3ca5576208e38bc728f11` |
| `certificate/verify_lb8_int128.cpp` | `21,627` | `604c43cede4fc7e12f45f5f1eadfe53942662bd0cb594c3ddfabea9bdcf3db1a` |
| `certificate/top50_lb8_exact.txt` | `2,003` | `8e0e5171896285737ebea9c84af9cba249c69204a680bd9079a74a74bf193989` |
| `Solution.lean` | `5,758` | `014911d0ddccd2f9c5f85b71adea7e90e13c0223117e9dc1721c276e9ea9b313` |
| `Challenge.lean` | `2,936` | `9a07241725bd3b9749f8a59798efe7e4087a55b198f2204a19d60a9e6604d85f` |
| `AxiomAudit.lean` | `190` | `10466c5a0b6a41130109f911ff788c390f818210feeb7f6ed343a99e69e5648b` |
| `comparator.json` | `248` | `14cf2f432116e02717525f20a8f0c09de042dcd079814710c12f4aa30fd1ee12` |
| `formalization.yaml` | `6,599` | `3850a20790c0c67efbdf5bd5d083cebbbc8a9381745f0d57f0f4db5c251a0ae3` |

Full repository checksums for every payload file (`274` clean files, excluding `.lake/` and `.git/`) are recorded in `SHA256SUMS.txt`.

---

## 6. Reference Verifiers, `top50_lb8_exact.txt` Format & Measured Workstation Footprint

### Verification Division of Coverage
- **Complete exhaustive 6,178-graph verification:** performed independently by BOTH (a) the Lean 4.36.0 kernel (`Solution` + `leanchecker --fresh -v Solution`, covering all 6,178 representatives and proving the finite-$n$ and asymptotic theorems end-to-end) and (b) `certificate/verify_lb8_int128.cpp` (exact `__int128_t` + dual-prime CRT over all 6,178 canonical 8-vertex graphs in `< 1s`).
- **Pure-Python zero-float spot-check:** `certificate/verify_lb8_exact.py` independently verifies the exact rational bound, checks `cert_lb8_int.bin` EOF/dimensions, cross-checks all 5 tightest graphs from `certificate/top50_lb8_exact.txt` bit-for-bit (`diff = 0`) using only Python `int` and `fractions.Fraction`, and runs 2 planted-error negative controls.
- **`certificate/top50_lb8_exact.txt` format:** Plain UTF-8 LF text file:
  - Line 1 (header): `<scale_S> <min_slack_TARGET> <DENOM>` (space-separated integers).
  - Lines 2–51 (50 tightest graphs sorted ascending by slack): `<gi> <canon8_mask> <k5_count> <exact_integer_slack>`.

### Reference Commands

```bash
# 1. Verify all file checksums
sha256sum -c SHA256SUMS.txt

# 2. Full exhaustive 6,178-graph exact C++ __int128 + CRT verifier (read-only unless argv[2] is passed)
g++ -O3 -std=c++17 -fopenmp certificate/verify_lb8_int128.cpp -o /tmp/verify_lb8_int128
/tmp/verify_lb8_int128 certificate/cert_lb8_int.bin

# 3. Pure-Python zero-float exact cross-check + negative controls
uv run python -B -W error certificate/verify_lb8_exact.py

# 4. Full Lean 4.36.0 Init-only proof build, axiom audit, and fresh kernel replay
lake --wfail build Solution
lake build Challenge
lake env lean AxiomAudit.lean
lake env leanchecker --fresh -v Solution
```

### Measured Workstation Footprint

Reference workstation:
- **CPU**: AMD Ryzen 7 3800X (8C / 16T)
- **RAM**: 31.9 GiB
- **OS**: Windows 10 Pro (10.0.19045)
- **Toolchain**: `leanprover/lean4:v4.36.0` (`Init` only; zero external Lean packages)

Observed results:
1. **`verify_lb8_int128.cpp` (all 6,178 graphs, `__int128` + CRT):** Exit `0`, wall time `0.45s`, `CRT_err = 0`, `MEETS CLAIM 15241619/10^10: YES`, `BEATS [Du2026-89b]: YES`, Negative Control 1 PASS.
2. **`verify_lb8_exact.py` (zero-float Python cross-check):** Exit `0`, wall time `< 2s`, `diff = 0` on all 5 tightest graphs, `2/2` negative controls PASS.
3. **`lake --wfail build Solution`:** Exit `0` (518 jobs, 0 warnings, 0 errors), wall time `5,637,736 ms` (`1h 33m 58s`, throttled to 2 concurrent heavy module lanes by the DAG; ~`400–800 MiB` per `lean.exe` lane on this repo; an unrelated concurrent Lean job shared the machine during the run).
4. **`lake build Challenge`:** Exit `0` (`1.3s`, single intentional Comparator placeholder `sorry` at `Challenge.lean:69`).
5. **`lake env lean AxiomAudit.lean`:** Exit `0`. `#guard_msgs` confirms:
   `'C89bRamseyK5.ramsey_k5_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`
   (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
6. **`lake env leanchecker --fresh -v Solution`:** Exit `0`, wall time `11,578,220 ms` (`3h 12m 58s`), peak `leanchecker` working set `2,725.8 MiB` (`2.66 GiB`).
7. **Repository footprint:** `260` `.lean` files, max physical lines per `.lean` file = `1,516` (`RamseyK5/Cert/SymQ6_0.lean`, Palomar cap `10,000`), total repository payload (excluding `.lake/`) = `68.4 MiB` (Palomar cap `500 MiB`), strictly LF (`\n`) line endings, zero `native_decide`/`ofReduceBool`/`unsafe`/`partial`/`extern`.
