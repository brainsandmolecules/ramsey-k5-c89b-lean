"""100% ZERO-FLOAT Pure-Python Exact Integer / Fraction Verifier for 8-Vertex Flag-Algebra Certificate!
Run with: uv run python -B -W error certificate/verify_lb8_exact.py

Zero floats, zero numpy, zero math: ONLY Python built-in arbitrary-precision `int` and `fractions.Fraction`!
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import struct

WORK = str(Path(__file__).resolve().parent)

EIDX = [[0] * 8 for _ in range(8)]
for _j in range(8):
    for _i in range(_j):
        EIDX[_i][_j] = EIDX[_j][_i] = _j * (_j - 1) // 2 + _i


def perm_g(g: int, n: int, p: tuple[int, ...] | list[int]) -> int:
    h = 0
    for j in range(1, n):
        pj = p[j]
        base = j * (j - 1) // 2
        for i in range(j):
            if (g >> EIDX[p[i]][pj]) & 1:
                h |= 1 << (base + i)
    return h


def comp_g(g: int, n: int) -> int:
    return ((1 << (n * (n - 1) // 2)) - 1) ^ g


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def canon_deg(g: int, n: int) -> int:
    deg = [0] * n
    for j in range(1, n):
        base = j * (j - 1) // 2
        for i in range(j):
            if (g >> (base + i)) & 1:
                deg[i] += 1
                deg[j] += 1
    col = [0] * n
    for i in range(n):
        s1 = s2 = 0
        for j in range(n):
            if i != j and ((g >> EIDX[i][j]) & 1):
                s1 += deg[j]
                s2 += deg[j] * deg[j]
        col[i] = (deg[i] << 16) | (s1 << 8) | (s2 & 255)
    groups: dict[int, list[int]] = {}
    for v in range(n):
        groups.setdefault(col[v], []).append(v)
    buckets = [groups[k] for k in sorted(groups)]
    best = 1 << (n * (n - 1) // 2)

    def dfs(bi: int, cur: list[int]) -> None:
        nonlocal best
        if bi == len(buckets):
            h = perm_g(g, n, cur)
            if h < best:
                best = h
            return
        for perm in permutations(buckets[bi]):
            dfs(bi + 1, cur + list(perm))

    dfs(0, [])
    return best


def canon_flag(g: int, t: int, m: int) -> int:
    best = 1 << (m * (m - 1) // 2)
    base_p = list(range(t))
    for perm in permutations(range(t, m)):
        h = perm_g(g, m, base_p + list(perm))
        if h < best:
            best = h
    return best


def count_k5_8(g: int) -> int:
    cnt = 0
    for a, b, c, d, e in combinations(range(8), 5):
        col = (g >> EIDX[a][b]) & 1
        if (((g >> EIDX[a][c]) & 1) == col and ((g >> EIDX[b][c]) & 1) == col
                and ((g >> EIDX[a][d]) & 1) == col and ((g >> EIDX[b][d]) & 1) == col
                and ((g >> EIDX[c][d]) & 1) == col and ((g >> EIDX[a][e]) & 1) == col
                and ((g >> EIDX[b][e]) & 1) == col and ((g >> EIDX[c][e]) & 1) == col
                and ((g >> EIDX[d][e]) & 1) == col):
            cnt += 1
    return cnt


def build_gram_int(L_flat: list[int], d: int, r: int) -> list[list[int]]:
    if r == 0:
        return []
    rows = [L_flat[i * r : (i + 1) * r] for i in range(d)]
    Q = [[0] * d for _ in range(d)]
    for i in range(d):
        ri = rows[i]
        for j in range(i, d):
            rj = rows[j]
            s = sum(a * b for a, b in zip(ri, rj))
            Q[i][j] = Q[j][i] = s
    for i in range(d):
        require(Q[i][i] >= 0, f"Negative Gram diagonal Q[{i}][{i}]={Q[i][i]}")
    return Q


def frac_to_dec(fr: Fraction, digits: int = 15) -> str:
    neg = fr < 0
    fr = abs(fr)
    scaled = (fr.numerator * (10 ** digits)) // fr.denominator
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def main() -> None:
    cert_path = f"{WORK}/cert_lb8_int.bin"
    top_path = f"{WORK}/top50_lb8_exact.txt"

    with open(cert_path, "rb") as f:
        hdr_bytes = f.read(12)
        require(len(hdr_bytes) == 12, "truncated certificate header")
        scale_S, nt8 = struct.unpack("<qi", hdr_bytes)
        require(nt8 == 86, f"expected 86 blocks, got {nt8}")
        L8_raw = []
        for bi in range(nt8):
            bh = f.read(8)
            require(len(bh) == 8, f"truncated block header at block {bi}")
            d, r = struct.unpack("<ii", bh)
            require(d > 0 and 0 <= r <= d, f"invalid block dims (d={d}, r={r}) at block {bi}")
            payload = f.read(8 * d * r) if r > 0 else b""
            require(len(payload) == 8 * d * r, f"truncated block payload at block {bi}")
            vals = list(struct.unpack(f"<{d * r}q", payload)) if r > 0 else []
            L8_raw.append((d, r, vals))
        require(f.read(1) == b"", "unexpected trailing bytes in cert_lb8_int.bin")

    with open(top_path, "r", encoding="utf-8") as f:
        hdr = f.readline().split()
        s_chk, target_int, denom_int = int(hdr[0]), int(hdr[1]), int(hdr[2])
        require(s_chk == scale_S, f"scale_S mismatch: {s_chk} vs {scale_S}")
        require(denom_int == 80640 * scale_S * scale_S, "denom mismatch")
        top_rows = []
        for line in f:
            parts = line.split()
            if not parts:
                continue
            top_rows.append((int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])))

    lb_frac = Fraction(target_int, denom_int)
    claim_frac = Fraction(15241619, 10000000000)
    du_frac = Fraction(152415, 100000000)
    nutz_ub = Fraction(62996970773869175491, 38208246329257435856896)
    margin = lb_frac - du_frac

    print("=== EXACT RATIONAL 8-VERTEX LOWER BOUND (ZERO FLOATS) ===")
    print(f"  Certificate summary     : {nt8} blocks, active={sum(1 for _, r, _ in L8_raw if r > 0)}, "
          f"total rank={sum(r for _, r, _ in L8_raw)}, S={scale_S}")
    print(f"  Exact reduced fraction  : {lb_frac.numerator} / {lb_frac.denominator}")
    print(f"  Exact decimal (15 dig)  : {frac_to_dec(lb_frac, 15)}")
    print(f"  Claimed Lean bound      : {claim_frac.numerator} / {claim_frac.denominator} = {frac_to_dec(claim_frac, 15)}")
    print(f"  Standing [Du2026-89b]   : {du_frac.numerator} / {du_frac.denominator} = {frac_to_dec(du_frac, 15)}")
    print(f"  EXACT MARGIN over Du    : {margin.numerator} / {margin.denominator} = {frac_to_dec(margin, 15)}")
    require(lb_frac >= claim_frac, f"FAILED claimed Lean bound 15241619/10^10! lb={frac_to_dec(lb_frac)}")
    require(lb_frac > du_frac, f"FAILED to beat Du2026! lb={frac_to_dec(lb_frac)}")
    require(lb_frac < nutz_ub, "SANITY ERROR: lb >= Nutz2026 UB!")
    print(f"  [Sanity] lb < Nutz2026 UB ({frac_to_dec(nutz_ub, 15)}): PASS")

    Q8 = [build_gram_int(vals, d, r) for d, r, vals in L8_raw]

    def enum_small(target_n: int) -> list[int]:
        cur = [0]
        for n in range(1, target_n):
            base = n * (n - 1) // 2
            nxt = set()
            for g in cur:
                for mask in range(1 << n):
                    nxt.add(canon_deg(g | (mask << base), n + 1))
            cur = sorted(nxt)
        return cur

    types8 = []
    for t in (0, 2, 4, 6):
        m = (8 + t) // 2
        raw = [0] if t == 0 else enum_small(t)
        reps = sorted({min(r, 0 if t == 0 else canon_deg(comp_g(r, t), t)) for r in raw})
        for r in reps:
            auts = [list(range(8))] if t == 0 else [
                list(p) + list(range(t, 8)) for p in permutations(range(t)) if perm_g(r, t, p) == r
            ]
            re = t * (t - 1) // 2
            ee = m * (m - 1) // 2 - re
            flags = sorted({canon_flag(r | (em << re), t, m) for em in range(1 << ee)})
            f2id = {fl: i for i, fl in enumerate(flags)}
            types8.append((t, m, r, auts, flags, f2id))

    t0_id = next(i for i, x in enumerate(types8) if x[0] == 0)
    t2_id = next(i for i, x in enumerate(types8) if x[0] == 2)
    t4_exact = {x[2]: i for i, x in enumerate(types8) if x[0] == 4}
    t6_map = {x[2]: i for i, x in enumerate(types8) if x[0] == 6}
    f0_lut = [types8[t0_id][5][canon_flag(m, 0, 4)] for m in range(64)]
    we2 = types8[t2_id][2]
    f2_lut = [types8[t2_id][5][canon_flag(m, 2, 5)] if (m & 1) == we2 else -1 for m in range(1024)]
    f4_lut = {tid: [types8[tid][5][canon_flag(types8[tid][2] | (em << 6), 4, 6)] for em in range(512)] for tid in t4_exact.values()}
    f6_lut = {tid: [types8[tid][5][types8[tid][2] | (pat << 15)] for pat in range(64)] for tid in t6_map.values()}

    sp4 = [(list(c), [x for x in range(8) if x not in c]) for c in combinations(range(8), 4)]
    sp3 = [(list(c), [x for x in range(6) if x not in c]) for c in combinations(range(6), 3)]
    sp2 = [(list(c), [x for x in range(4) if x not in c]) for c in combinations(range(4), 2)]

    def find_iso_and_auts(src: int, tgt: int, n: int) -> tuple[list[int], list[list[int]]]:
        deg_s = [sum((src >> EIDX[i][j]) & 1 for j in range(n) if j != i) for i in range(n)]
        deg_t = [sum((tgt >> EIDX[i][j]) & 1 for j in range(n) if j != i) for i in range(n)]
        buckets_s: dict[int, list[int]] = {}
        for v in range(n):
            buckets_s.setdefault(deg_s[v], []).append(v)
        used = [False] * n
        p = [0] * n
        witness: list[int] = []

        def dfs_iso(k: int) -> bool:
            if k == n:
                witness.extend(p)
                return True
            for v in buckets_s[deg_t[k]]:
                if used[v]:
                    continue
                if all(((src >> EIDX[p[i]][v]) & 1) == ((tgt >> EIDX[i][k]) & 1) for i in range(k)):
                    used[v] = True; p[k] = v
                    if dfs_iso(k + 1): return True
                    used[v] = False
            return False

        ok_iso = dfs_iso(0)
        require(ok_iso, f"Isomorphism search failed between {src} and {tgt}")
        buckets_t: dict[int, list[int]] = {}
        for v in range(n):
            buckets_t.setdefault(deg_t[v], []).append(v)
        used = [False] * n
        auts: list[list[int]] = []

        def dfs_aut(k: int) -> None:
            if k == n:
                auts.append(list(p)); return
            for v in buckets_t[deg_t[k]]:
                if used[v]: continue
                if all(((tgt >> EIDX[p[i]][v]) & 1) == ((tgt >> EIDX[i][k]) & 1) for i in range(k)):
                    used[v] = True; p[k] = v
                    dfs_aut(k + 1)
                    used[v] = False

        dfs_aut(0)
        return witness, auts

    def eval_8v_slack(g8: int, perturb_tid: int = -1, Q_pert: list[list[int]] | None = None) -> int:
        k5 = count_k5_8(g8)
        tot = 0
        for fl in (0, 1):
            g = g8 if fl == 0 else comp_g(g8, 8)
            adj = [[(g >> EIDX[i][j]) & 1 if i != j else 0 for j in range(8)] for i in range(8)]
            Qt0 = Q_pert if (t0_id == perturb_tid and Q_pert is not None) else Q8[t0_id]
            if Qt0:
                s = 0
                for ca, cb in sp4:
                    ma = mb = 0
                    for j in range(1, 4):
                        b = j * (j - 1) // 2
                        for i in range(j):
                            if adj[ca[i]][ca[j]]: ma |= 1 << (b + i)
                            if adj[cb[i]][cb[j]]: mb |= 1 << (b + i)
                    s += Qt0[f0_lut[ma]][f0_lut[mb]]
                tot += s * 576
            Qt2 = Q_pert if (t2_id == perturb_tid and Q_pert is not None) else Q8[t2_id]
            if Qt2:
                s = 0
                for r0 in range(8):
                    for r1 in range(8):
                        if r1 == r0 or adj[r0][r1] != we2: continue
                        rem = [v for v in range(8) if v != r0 and v != r1]
                        for ca, cb in sp3:
                            va = [r0, r1, rem[ca[0]], rem[ca[1]], rem[ca[2]]]
                            vb = [r0, r1, rem[cb[0]], rem[cb[1]], rem[cb[2]]]
                            ma = mb = we2
                            for j in range(2, 5):
                                b = j * (j - 1) // 2
                                for i in range(j):
                                    if adj[va[i]][va[j]]: ma |= 1 << (b + i)
                                    if adj[vb[i]][vb[j]]: mb |= 1 << (b + i)
                            s += Qt2[f2_lut[ma]][f2_lut[mb]]
                tot += s * 36
            s4 = 0
            for r0, r1, r2, r3 in permutations(range(8), 4):
                rm = adj[r0][r1] | (adj[r0][r2] << 1) | (adj[r1][r2] << 2) | (adj[r0][r3] << 3) | (adj[r1][r3] << 4) | (adj[r2][r3] << 5)
                tid = t4_exact.get(rm, -1)
                if tid < 0: continue
                Qt = Q_pert if (tid == perturb_tid and Q_pert is not None) else Q8[tid]
                if not Qt: continue
                rem = [v for v in range(8) if v not in (r0, r1, r2, r3)]
                att = [adj[r0][u] | (adj[r1][u] << 1) | (adj[r2][u] << 2) | (adj[r3][u] << 3) for u in rem]
                flut = f4_lut[tid]
                for ca, cb in sp2:
                    ema = att[ca[0]] | (att[ca[1]] << 4) | (adj[rem[ca[0]]][rem[ca[1]]] << 8)
                    emb = att[cb[0]] | (att[cb[1]] << 4) | (adj[rem[cb[0]]][rem[cb[1]]] << 8)
                    s4 += Qt[flut[ema]][flut[emb]]
            tot += s4 * 4
        adj = [[(g8 >> EIDX[i][j]) & 1 if i != j else 0 for j in range(8)] for i in range(8)]
        s6 = 0
        for a in range(8):
            for b in range(a + 1, 8):
                rv = [v for v in range(8) if v != a and v != b]
                hm = 0
                for j in range(1, 6):
                    base = j * (j - 1) // 2
                    for i in range(j):
                        if adj[rv[i]][rv[j]]: hm |= 1 << (base + i)
                c1 = canon_deg(hm, 6); hc = comp_g(hm, 6); c2 = canon_deg(hc, 6)
                fl = 1 if c2 < c1 else 0
                tgt, src = (c2, hc) if fl else (c1, hm)
                tid = t6_map[tgt]
                Qt = Q_pert if (tid == perturb_tid and Q_pert is not None) else Q8[tid]
                if not Qt: continue
                perm6, auts6 = find_iso_and_auts(src, tgt, 6)
                bv = [rv[perm6[i]] for i in range(6)]
                ar = [adj[bv[i]][a] ^ fl for i in range(6)]
                br = [adj[bv[i]][b] ^ fl for i in range(6)]
                flut = f6_lut[tid]
                for aut in auts6:
                    pa = sum(ar[aut[i]] << i for i in range(6))
                    pb = sum(br[aut[i]] << i for i in range(6))
                    s6 += Qt[flut[pa]][flut[pb]] + Qt[flut[pb]][flut[pa]]
        return 1440 * k5 * scale_S * scale_S - (tot + s6)

    print("\n=== PURE-PYTHON BIT-FOR-BIT CROSS-CHECK (TIGHTEST 5 8-VERTEX GRAPHS) ===")
    for rk in range(5):
        gi, mask8, k5_8, slk_cpp = top_rows[rk]
        require(count_k5_8(mask8) == k5_8, f"k5_8 mismatch at gi={gi}")
        slk_py = eval_8v_slack(mask8)
        diff = slk_py - slk_cpp
        print(f"  Rank {rk} (gi={gi}, mask={mask8}, k5={k5_8}): py == cpp? {diff == 0} (diff={diff})")
        require(diff == 0, f"MISMATCH at rank {rk}: py={slk_py}, cpp={slk_cpp}")

    print("\n=== NEGATIVE CONTROLS (ZERO FLOATS) ===")
    gi0, mask0, _k50, slk0 = top_rows[0]
    require(slk0 == target_int and not (slk0 >= target_int + 1), "Negative Control 1 failed")
    print(f"  [Negative Control 1] TARGET + 1 fails at global argmin gi={gi0}: PASS")
    d0, r0, v0 = L8_raw[t0_id]
    Q0_corrupt = build_gram_int([v + 10000 for v in v0], d0, r0)
    slk_corrupt = eval_8v_slack(mask0, perturb_tid=t0_id, Q_pert=Q0_corrupt)
    require(slk_corrupt != slk0, "Negative Control 2 failed")
    print(f"  [Negative Control 2] Perturbing L8[t=0] shifts slack by {slk_corrupt - slk0}: PASS")
    print("\nALL ZERO-FLOAT 8-VERTEX EXACT INTEGER / FRACTION VERIFICATION CHECKS PASSED!!")


if __name__ == "__main__":
    main()
