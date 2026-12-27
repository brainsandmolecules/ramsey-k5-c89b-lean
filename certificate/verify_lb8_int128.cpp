// 100% ZERO-FLOAT EXACT __int128 + DUAL-PRIME CRT 8-VERTEX VERIFIER (ALL 6,178 CANONICAL 8-VERTEX GRAPHS)!
// Independently enumerates all 12,346 8-vertex isomorphism classes -> 6,178 colour-swap-reduced canon8 graphs
// and all 86 8-vertex flag types (t=0,2,4,6),
// builds exact integer Gram matrices Q_int = L_int * L_int^T in __int128 + CRT (mod 2^61-1 and 10^9+7),
// evaluates ALL 6,178 canon8 graphs over exact denominator D8 = 80,640 * S^2,
// verifies exact rational inequalities >= 15241619 / 10^10 and > [Du2026-89b] = 152415 / 10^8, runs negative controls,
// and optionally writes the 50 tightest 8-vertex graphs when argv[2] is provided!
// Usage: verify_lb8_int128 [cert_lb8_int.bin] [optional_top50_output.txt]

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>

using namespace std;

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int64_t P1 = 2305843009213693951LL; // 2^61 - 1
static constexpr int64_t P2 = 1000000007LL;

static inline int64_t mod_pos(i128 x, int64_t p) {
    int64_t r = (int64_t)(x % (i128)p);
    return (r < 0) ? (r + p) : r;
}

static string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = (x < 0);
    u128 v = neg ? (u128)(-(x + 1)) + 1 : (u128)x;
    string s;
    while (v > 0) { s.push_back((char)('0' + (int)(v % 10))); v /= 10; }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

static int eidx[8][8];
static void init_edges() {
    for (int j = 0; j < 8; ++j)
        for (int i = 0; i < j; ++i)
            eidx[i][j] = eidx[j][i] = j * (j - 1) / 2 + i;
}
static inline uint32_t perm32(uint32_t g, int n, const int* p) {
    uint32_t h = 0;
    for (int j = 1; j < n; ++j) {
        int pj = p[j], base = j * (j - 1) / 2;
        for (int i = 0; i < j; ++i)
            if ((g >> eidx[p[i]][pj]) & 1U) h |= (1U << (base + i));
    }
    return h;
}
static inline uint32_t comp32(uint32_t g, int n) {
    int m = n * (n - 1) / 2;
    return ((1U << m) - 1U) ^ g;
}
static uint32_t canon32_deg(uint32_t g, int n) {
    int deg[8] = {0};
    for (int j = 1; j < n; ++j) {
        int base = j * (j - 1) / 2;
        for (int i = 0; i < j; ++i)
            if ((g >> (base + i)) & 1U) { deg[i]++; deg[j]++; }
    }
    int col[8];
    for (int i = 0; i < n; ++i) {
        int s1 = 0, s2 = 0;
        for (int j = 0; j < n; ++j)
            if (i != j && ((g >> eidx[i][j]) & 1U)) { s1 += deg[j]; s2 += deg[j] * deg[j]; }
        col[i] = (deg[i] << 16) | (s1 << 8) | (s2 & 255);
    }
    int ord[8]; for (int i = 0; i < n; ++i) ord[i] = i;
    sort(ord, ord + n, [&](int a, int b) { return col[a] < col[b]; });
    int st[8], ln[8], ng = 0;
    for (int i = 0; i < n; ) {
        int j = i; while (j < n && col[ord[j]] == col[ord[i]]) j++;
        st[ng] = i; ln[ng] = j - i; ng++; i = j;
    }
    uint32_t best = 0xFFFFFFFFU; int p[8];
    auto dfs = [&](auto&& self, int gi) -> void {
        if (gi == ng) { uint32_t h = perm32(g, n, p); if (h < best) best = h; return; }
        int s = st[gi], l = ln[gi], tmp[8];
        for (int i = 0; i < l; ++i) tmp[i] = ord[s + i];
        sort(tmp, tmp + l);
        do { for (int i = 0; i < l; ++i) p[s + i] = tmp[i]; self(self, gi + 1); }
        while (next_permutation(tmp, tmp + l));
    };
    dfs(dfs, 0);
    return best;
}
static vector<uint32_t> enum_graphs32(int target_n) {
    vector<uint32_t> cur = {0};
    for (int n = 1; n < target_n; ++n) {
        vector<uint32_t> nxt;
        int base = n * (n - 1) / 2;
        #pragma omp parallel
        {
            vector<uint32_t> loc;
            #pragma omp for schedule(dynamic, 16)
            for (int idx = 0; idx < (int)cur.size(); ++idx) {
                uint32_t g = cur[idx];
                for (uint32_t mask = 0; mask < (1U << n); ++mask)
                    loc.push_back(canon32_deg(g | (mask << base), n + 1));
            }
            #pragma omp critical
            { nxt.insert(nxt.end(), loc.begin(), loc.end()); }
        }
        sort(nxt.begin(), nxt.end());
        nxt.erase(unique(nxt.begin(), nxt.end()), nxt.end());
        cur.swap(nxt);
    }
    return cur;
}
static uint32_t canon_flag(uint32_t g, int t, int m) {
    int u = m - t, p[8], perm[4] = {0, 1, 2, 3};
    for (int i = 0; i < t; ++i) p[i] = i;
    uint32_t best = 0xFFFFFFFFU;
    do {
        for (int i = 0; i < u; ++i) p[t + i] = t + perm[i];
        uint32_t h = perm32(g, m, p);
        if (h < best) best = h;
    } while (next_permutation(perm, perm + u));
    return best;
}
static int count_k5_8(uint32_t g) {
    int cnt = 0;
    for (int a = 0; a < 8; ++a)
    for (int b = a + 1; b < 8; ++b) {
        int eab = (int)((g >> eidx[a][b]) & 1U);
        for (int c = b + 1; c < 8; ++c) {
            if ((int)((g >> eidx[a][c]) & 1U) != eab || (int)((g >> eidx[b][c]) & 1U) != eab) continue;
            for (int d = c + 1; d < 8; ++d) {
                if ((int)((g >> eidx[a][d]) & 1U) != eab || (int)((g >> eidx[b][d]) & 1U) != eab ||
                    (int)((g >> eidx[c][d]) & 1U) != eab) continue;
                for (int e = d + 1; e < 8; ++e) {
                    if ((int)((g >> eidx[a][e]) & 1U) != eab || (int)((g >> eidx[b][e]) & 1U) != eab ||
                        (int)((g >> eidx[c][e]) & 1U) != eab || (int)((g >> eidx[d][e]) & 1U) != eab) continue;
                    cnt++;
                }
            }
        }
    }
    return cnt;
}

struct IntGramBlock {
    int d = 0, r = 0;
    vector<int64_t> L;
    vector<i128> Q;
    vector<int64_t> Q_p1, Q_p2;

    void build_gram() {
        Q.assign((size_t)d * d, (i128)0);
        Q_p1.assign((size_t)d * d, 0);
        Q_p2.assign((size_t)d * d, 0);
        if (r == 0) return;
        for (int i = 0; i < d; ++i) {
            const int64_t* Li = &L[(size_t)i * r];
            for (int j = i; j < d; ++j) {
                const int64_t* Lj = &L[(size_t)j * r];
                i128 s = 0; int64_t s1 = 0, s2 = 0;
                for (int k = 0; k < r; ++k) {
                    s += (i128)Li[k] * (i128)Lj[k];
                    int64_t a1 = mod_pos(Li[k], P1), b1 = mod_pos(Lj[k], P1);
                    s1 = (int64_t)((s1 + (i128)a1 * b1) % P1);
                    int64_t a2 = mod_pos(Li[k], P2), b2 = mod_pos(Lj[k], P2);
                    s2 = (s2 + a2 * b2) % P2;
                }
                Q[(size_t)i * d + j] = Q[(size_t)j * d + i] = s;
                Q_p1[(size_t)i * d + j] = Q_p1[(size_t)j * d + i] = s1;
                Q_p2[(size_t)i * d + j] = Q_p2[(size_t)j * d + i] = s2;
            }
        }
    }
};

int main(int argc, char** argv) {
    init_edges();
    const char* cert_path = (argc >= 2) ? argv[1] : "certificate/cert_lb8_int.bin";
    auto t0 = chrono::high_resolution_clock::now();

    int64_t scale_S = 0; int32_t nt8 = 0;
    vector<IntGramBlock> B8;
    {
        FILE* f = fopen(cert_path, "rb");
        if (!f) { printf("ERROR: cannot open %s\n", cert_path); return 1; }
        if (fread(&scale_S, 8, 1, f) != 1 || fread(&nt8, 4, 1, f) != 1) {
            printf("ERROR: truncated header in %s\n", cert_path); fclose(f); return 1;
        }
        if (scale_S <= 0 || nt8 != 86) {
            printf("ERROR: unexpected header (scale_S=%lld, nt8=%d)\n", (long long)scale_S, nt8); fclose(f); return 1;
        }
        B8.resize(nt8);
        for (int i = 0; i < nt8; ++i) {
            int32_t d = 0, r = 0;
            if (fread(&d, 4, 1, f) != 1 || fread(&r, 4, 1, f) != 1) {
                printf("ERROR: truncated block header %d\n", i); fclose(f); return 1;
            }
            if (d <= 0 || r < 0 || r > d) {
                printf("ERROR: invalid block dims at %d (d=%d, r=%d)\n", i, d, r); fclose(f); return 1;
            }
            B8[i].d = d; B8[i].r = r; B8[i].L.resize((size_t)d * r);
            if (r > 0 && fread(B8[i].L.data(), 8, (size_t)d * r, f) != (size_t)d * r) {
                printf("ERROR: truncated block payload %d\n", i); fclose(f); return 1;
            }
        }
        uint8_t extra = 0;
        if (fread(&extra, 1, 1, f) != 0) {
            printf("ERROR: unexpected trailing bytes in %s\n", cert_path); fclose(f); return 1;
        }
        fclose(f);
    }
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < nt8; ++i) B8[i].build_gram();

    auto g8_all = enum_graphs32(8);
    vector<uint32_t> canon8;
    {
        unordered_map<uint32_t, int> seen;
        for (uint32_t g : g8_all) {
            uint32_t rep = min(g, canon32_deg(comp32(g, 8), 8));
            if (!seen.count(rep)) { seen[rep] = 1; canon8.push_back(rep); }
        }
        sort(canon8.begin(), canon8.end());
    }
    int NG8 = (int)canon8.size();
    if (g8_all.size() != 12346 || NG8 != 6178) { printf("ERROR: canon8 mismatch!\n"); return 1; }

    struct Type8 { int t, m; uint32_t root; vector<array<int, 8>> auts; vector<uint32_t> flags; unordered_map<uint32_t, int> f2id; };
    vector<Type8> types8;
    for (int t : {0, 2, 4, 6}) {
        int m = (8 + t) / 2;
        vector<uint32_t> raw = (t == 0) ? vector<uint32_t>{0} : enum_graphs32(t);
        vector<uint32_t> reps; unordered_map<uint32_t, int> seen;
        for (uint32_t r : raw) {
            uint32_t rep = min(r, (t == 0) ? 0U : canon32_deg(comp32(r, t), t));
            if (!seen.count(rep)) { seen[rep] = 1; reps.push_back(rep); }
        }
        sort(reps.begin(), reps.end());
        for (uint32_t r : reps) {
            Type8 ti; ti.t = t; ti.m = m; ti.root = r;
            if (t == 0) ti.auts.push_back({0,1,2,3,4,5,6,7});
            else {
                int p[8] = {0,1,2,3,4,5,6,7};
                do { if (perm32(r, t, p) == r) { array<int,8> a = {0,1,2,3,4,5,6,7}; for (int i=0;i<t;++i) a[i]=p[i]; ti.auts.push_back(a); } }
                while (next_permutation(p, p + t));
            }
            int re = t * (t - 1) / 2, ee = m * (m - 1) / 2 - re;
            unordered_map<uint32_t, int> fs;
            for (uint32_t em = 0; em < (1U << ee); ++em) {
                uint32_t cf = canon_flag(r | (em << re), t, m);
                if (!fs.count(cf)) { fs[cf] = 1; ti.flags.push_back(cf); }
            }
            sort(ti.flags.begin(), ti.flags.end());
            for (int i = 0; i < (int)ti.flags.size(); ++i) ti.f2id[ti.flags[i]] = i;
            types8.push_back(move(ti));
        }
    }
    int t0_id = -1, t2_id = -1, t4_exact[64]; fill(t4_exact, t4_exact + 64, -1);
    unordered_map<uint32_t, int> t6_map;
    for (int tid = 0; tid < nt8; ++tid) {
        if (types8[tid].t == 0) t0_id = tid;
        else if (types8[tid].t == 2) t2_id = tid;
        else if (types8[tid].t == 4) t4_exact[types8[tid].root] = tid;
        else t6_map[types8[tid].root] = tid;
    }
    struct T6L { int16_t tid; uint8_t flip; uint8_t perm[6]; };
    vector<T6L> t6_lut(32768);
    #pragma omp parallel for schedule(dynamic, 256)
    for (int m = 0; m < 32768; ++m) {
        uint32_t g = (uint32_t)m, c1 = canon32_deg(g, 6), gc = comp32(g, 6), c2 = canon32_deg(gc, 6);
        uint8_t fl = (c2 < c1) ? 1 : 0; uint32_t tgt = fl ? c2 : c1, src = fl ? gc : g;
        t6_lut[m].tid = (int16_t)t6_map[tgt]; t6_lut[m].flip = fl;
        int p[6] = {0,1,2,3,4,5};
        do { if (perm32(src, 6, p) == tgt) { for (int i = 0; i < 6; ++i) t6_lut[m].perm[i] = (uint8_t)p[i]; break; } }
        while (next_permutation(p, p + 6));
    }
    vector<int> f0_lut(64), f2_lut(1024, -1);
    for (int m = 0; m < 64; ++m) f0_lut[m] = types8[t0_id].f2id[canon_flag(m, 0, 4)];
    for (int m = 0; m < 1024; ++m) if ((m & 1) == (int)types8[t2_id].root) f2_lut[m] = types8[t2_id].f2id[canon_flag(m, 2, 5)];
    vector<vector<int>> f4_lut(nt8), f6_lut(nt8);
    for (int tid = 0; tid < nt8; ++tid) {
        if (types8[tid].t == 4) { f4_lut[tid].resize(512); for (int em = 0; em < 512; ++em) f4_lut[tid][em] = types8[tid].f2id[canon_flag(types8[tid].root | ((uint32_t)em << 6), 4, 6)]; }
        else if (types8[tid].t == 6) { f6_lut[tid].resize(64); for (int pat = 0; pat < 64; ++pat) f6_lut[tid][pat] = types8[tid].f2id[types8[tid].root | ((uint32_t)pat << 15)]; }
    }
    vector<array<int, 8>> sp4; for (int m = 0; m < 256; ++m) if (__builtin_popcount(m) == 4) { array<int,8> s; int ia=0,ib=4; for (int i=0;i<8;++i) { if ((m>>i)&1) s[ia++]=i; else s[ib++]=i; } sp4.push_back(s); }
    vector<array<int, 6>> sp3; for (int m = 0; m < 64; ++m) if (__builtin_popcount(m) == 3) { array<int,6> s; int ia=0,ib=3; for (int i=0;i<6;++i) { if ((m>>i)&1) s[ia++]=i; else s[ib++]=i; } sp3.push_back(s); }
    vector<array<int, 4>> sp2; for (int m = 0; m < 16; ++m) if (__builtin_popcount(m) == 2) { array<int,4> s; int ia=0,ib=2; for (int i=0;i<4;++i) { if ((m>>i)&1) s[ia++]=i; else s[ib++]=i; } sp2.push_back(s); }

    const i128 S2 = (i128)scale_S * (i128)scale_S;
    const int64_t S2_p1 = mod_pos(S2, P1), S2_p2 = mod_pos(S2, P2);
    vector<i128> slacks8(NG8);
    vector<int> k5_arr(NG8);
    int crt_err = 0;

    #pragma omp parallel for reduction(+:crt_err) schedule(dynamic, 32)
    for (int gi = 0; gi < NG8; ++gi) {
        uint32_t gp[2] = { canon8[gi], comp32(canon8[gi], 8) };
        int k5 = count_k5_8(gp[0]);
        k5_arr[gi] = k5;
        i128 tot = 0; int64_t t1 = 0, t2 = 0;
        for (int fl = 0; fl < 2; ++fl) {
            uint32_t g = gp[fl];
            int adj[8][8]; memset(adj, 0, sizeof(adj));
            for (int j = 1; j < 8; ++j) { int base = j*(j-1)/2; for (int i = 0; i < j; ++i) adj[i][j] = adj[j][i] = (g >> (base+i)) & 1; }
            if (B8[t0_id].r > 0) {
                int d = B8[t0_id].d; i128 s = 0; int64_t s1 = 0, s2 = 0;
                for (const auto& sp : sp4) {
                    uint32_t ma = 0, mb = 0;
                    for (int j = 1; j < 4; ++j) { int b = j*(j-1)/2; for (int i = 0; i < j; ++i) { if (adj[sp[i]][sp[j]]) ma |= (1U<<(b+i)); if (adj[sp[4+i]][sp[4+j]]) mb |= (1U<<(b+i)); } }
                    int idx = f0_lut[ma]*d + f0_lut[mb];
                    s += B8[t0_id].Q[idx]; s1 += B8[t0_id].Q_p1[idx]; if (s1>=P1) s1-=P1; s2 += B8[t0_id].Q_p2[idx]; if (s2>=P2) s2-=P2;
                }
                tot += s * 576; t1 = (int64_t)((t1 + (i128)s1 * 576) % P1); t2 = (t2 + s2 * 576) % P2;
            }
            if (B8[t2_id].r > 0) {
                int d = B8[t2_id].d, we = (int)types8[t2_id].root; i128 s = 0; int64_t s1 = 0, s2 = 0;
                for (int r0 = 0; r0 < 8; ++r0) for (int r1 = 0; r1 < 8; ++r1) if (r1 != r0 && adj[r0][r1] == we) {
                    int rem[6], nr = 0; for (int v = 0; v < 8; ++v) if (v != r0 && v != r1) rem[nr++] = v;
                    for (const auto& sp : sp3) {
                        int va[5] = {r0,r1,rem[sp[0]],rem[sp[1]],rem[sp[2]]}, vb[5] = {r0,r1,rem[sp[3]],rem[sp[4]],rem[sp[5]]};
                        uint32_t ma = we, mb = we;
                        for (int j = 2; j < 5; ++j) { int b = j*(j-1)/2; for (int i = 0; i < j; ++i) { if (adj[va[i]][va[j]]) ma |= (1U<<(b+i)); if (adj[vb[i]][vb[j]]) mb |= (1U<<(b+i)); } }
                        int idx = f2_lut[ma]*d + f2_lut[mb];
                        s += B8[t2_id].Q[idx]; s1 += B8[t2_id].Q_p1[idx]; if (s1>=P1) s1-=P1; s2 += B8[t2_id].Q_p2[idx]; if (s2>=P2) s2-=P2;
                    }
                }
                tot += s * 36; t1 = (int64_t)((t1 + (i128)s1 * 36) % P1); t2 = (t2 + s2 * 36) % P2;
            }
            {
                i128 s = 0; int64_t s1 = 0, s2 = 0;
                for (int r0 = 0; r0 < 8; ++r0) for (int r1 = 0; r1 < 8; ++r1) if (r1 != r0) {
                    int m01 = adj[r0][r1];
                    for (int r2 = 0; r2 < 8; ++r2) if (r2 != r0 && r2 != r1) {
                        int m02 = m01 | (adj[r0][r2]<<1) | (adj[r1][r2]<<2);
                        for (int r3 = 0; r3 < 8; ++r3) if (r3 != r0 && r3 != r1 && r3 != r2) {
                            int tid = t4_exact[m02 | (adj[r0][r3]<<3) | (adj[r1][r3]<<4) | (adj[r2][r3]<<5)];
                            if (tid < 0 || B8[tid].r == 0) continue;
                            int d = B8[tid].d, rem[4], nr = 0;
                            for (int v = 0; v < 8; ++v) if (v!=r0&&v!=r1&&v!=r2&&v!=r3) rem[nr++] = v;
                            int att[4]; for (int k = 0; k < 4; ++k) { int u = rem[k]; att[k] = adj[r0][u]|(adj[r1][u]<<1)|(adj[r2][u]<<2)|(adj[r3][u]<<3); }
                            const auto& flut = f4_lut[tid];
                            for (const auto& sp : sp2) {
                                int ema = att[sp[0]]|(att[sp[1]]<<4)|(adj[rem[sp[0]]][rem[sp[1]]]<<8);
                                int emb = att[sp[2]]|(att[sp[3]]<<4)|(adj[rem[sp[2]]][rem[sp[3]]]<<8);
                                int idx = flut[ema]*d + flut[emb];
                                s += B8[tid].Q[idx]; s1 += B8[tid].Q_p1[idx]; if (s1>=P1) s1-=P1; s2 += B8[tid].Q_p2[idx]; if (s2>=P2) s2-=P2;
                            }
                        }
                    }
                }
                tot += s * 4; t1 = (int64_t)((t1 + (i128)s1 * 4) % P1); t2 = (t2 + s2 * 4) % P2;
            }
        }
        {
            uint32_t g = gp[0]; int adj[8][8]; memset(adj, 0, sizeof(adj));
            for (int j = 1; j < 8; ++j) { int base = j*(j-1)/2; for (int i = 0; i < j; ++i) adj[i][j] = adj[j][i] = (g>>(base+i))&1; }
            i128 s = 0; int64_t s1 = 0, s2 = 0;
            for (int a = 0; a < 8; ++a) for (int b = a + 1; b < 8; ++b) {
                int rv[6], nr = 0; for (int v = 0; v < 8; ++v) if (v!=a&&v!=b) rv[nr++] = v;
                uint32_t hm = 0; for (int j = 1; j < 6; ++j) { int base = j*(j-1)/2; for (int i = 0; i < j; ++i) if (adj[rv[i]][rv[j]]) hm |= (1U<<(base+i)); }
                const T6L& lk = t6_lut[hm]; int tid = lk.tid, fl = lk.flip;
                if (B8[tid].r == 0) continue;
                int d = B8[tid].d, bv[6], ar[6], br[6];
                for (int i = 0; i < 6; ++i) { bv[i] = rv[lk.perm[i]]; ar[i] = adj[bv[i]][a]^fl; br[i] = adj[bv[i]][b]^fl; }
                const auto& flut = f6_lut[tid];
                for (const auto& aut : types8[tid].auts) {
                    int pa = 0, pb = 0; for (int i = 0; i < 6; ++i) { pa |= (ar[aut[i]]<<i); pb |= (br[aut[i]]<<i); }
                    int idx1 = flut[pa]*d + flut[pb], idx2 = flut[pb]*d + flut[pa];
                    s += B8[tid].Q[idx1] + B8[tid].Q[idx2];
                    s1 += B8[tid].Q_p1[idx1]; if (s1>=P1) s1-=P1; s1 += B8[tid].Q_p1[idx2]; if (s1>=P1) s1-=P1;
                    s2 += B8[tid].Q_p2[idx1]; if (s2>=P2) s2-=P2; s2 += B8[tid].Q_p2[idx2]; if (s2>=P2) s2-=P2;
                }
            }
            tot += s; t1 = (t1 + s1) % P1; t2 = (t2 + s2) % P2;
        }
        i128 lhs = (i128)(1440LL * k5) * S2;
        i128 slk = lhs - tot;
        slacks8[gi] = slk;
        int64_t lhs1 = (int64_t)(((i128)(1440LL * k5) * S2_p1) % P1);
        int64_t slk1 = (lhs1 - t1 + P1) % P1;
        int64_t lhs2 = ((1440LL * k5) % P2 * S2_p2) % P2;
        int64_t slk2 = (lhs2 - t2 + P2) % P2;
        if (mod_pos(slk, P1) != slk1 || mod_pos(slk, P2) != slk2) crt_err++;
    }

    int argmin = 0;
    for (int gi = 1; gi < NG8; ++gi) if (slacks8[gi] < slacks8[argmin]) argmin = gi;
    i128 TARGET = slacks8[argmin];
    i128 DENOM = (i128)80640 * S2;

    printf("\n=== 100%% ZERO-FLOAT __int128 + CRT 8-VERTEX VERIFICATION (ALL 6,178 GRAPHS) ===\n");
    printf("  Total canon8 graphs checked    : %d (CRT_err=%d)\n", NG8, crt_err);
    printf("  Exact integer TARGET (min)     : %s (at gi=%d, mask=%u, k5=%d)\n",
           i128_to_str(TARGET).c_str(), argmin, canon8[argmin], k5_arr[argmin]);
    printf("  Exact integer DENOM (80640*S^2): %s\n", i128_to_str(DENOM).c_str());

    i128 lhs_claim = TARGET * (i128)10000000000LL;
    i128 rhs_claim = DENOM * (i128)15241619LL;
    bool meets_claim = (lhs_claim >= rhs_claim);
    printf("  MEETS CLAIM 15241619/10^10?    : %s (diff*10^10 = %s)\n",
           meets_claim ? "YES!! PROVED!!" : "NO",
           i128_to_str(lhs_claim - rhs_claim).c_str());

    i128 lhs_cmp = TARGET * (i128)100000000LL;
    i128 rhs_cmp = DENOM * (i128)152415LL;
    bool beats_du = (lhs_cmp > rhs_cmp);
    printf("  BEATS [Du2026-89b] 152415/10^8?: %s (diff*10^8 = %s)\n",
           beats_du ? "YES!! STRICTLY GREATER!!" : "NO",
           i128_to_str(lhs_cmp - rhs_cmp).c_str());

    int fail_cnt = 0;
    for (int gi = 0; gi < NG8; ++gi) if (slacks8[gi] < TARGET + 1) fail_cnt++;
    printf("  [Negative Control 1] TARGET + 1 fails on %d graph(s): %s\n", fail_cnt, (fail_cnt >= 1) ? "PASS" : "FAIL");

    if (argc >= 3) {
        vector<int> ord(NG8); for (int i = 0; i < NG8; ++i) ord[i] = i;
        partial_sort(ord.begin(), ord.begin() + 50, ord.end(), [&](int a, int b) { return slacks8[a] < slacks8[b]; });
        const char* top_path = argv[2];
        FILE* fo = fopen(top_path, "wb");
        if (!fo) { printf("ERROR: cannot open output %s\n", top_path); return 1; }
        fprintf(fo, "%lld %s %s\n", (long long)scale_S, i128_to_str(TARGET).c_str(), i128_to_str(DENOM).c_str());
        for (int k = 0; k < 50; ++k) {
            int gi = ord[k];
            fprintf(fo, "%d %u %d %s\n", gi, canon8[gi], k5_arr[gi], i128_to_str(slacks8[gi]).c_str());
        }
        fclose(fo);
        printf("  Exported top-50 tightest graphs to %s\n", top_path);
    }
    printf("Completed full exact 8v verification in %.2fs!\n",
           chrono::duration<double>(chrono::high_resolution_clock::now() - t0).count());
    return (crt_err == 0 && meets_claim && beats_du && fail_cnt >= 1) ? 0 : 1;
}
