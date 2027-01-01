// Tree cohomology and one-loop page for Sp(2) and Sp(4) in full colour, on rotation scalars or highest weights.
//
//   symplectic N w1 w2 [first b, last b] [seed]                    N = 2 or 4 is the size of the matrices, w1 <= w2
//
// This is colour.cpp with symplectic in place of traceless matrices. Three things differ: the matrix entries of a letter are
// (A, B; C, -A^T) with B, C symmetric, the numbers of singlets come from the characters of Sp(N), and the contraction is
//   sum_a t_a M t_a = -(tr M + M^tau),   sum_a t_a tr(t_a K) = -(K - K^tau),   up to a common factor,
// where M^tau is the reversed word, with a sign for each letter and for the order of the ghosts. The output is that of colour.cpp.
// For N = 2 it must agree with "colour 2".
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
#include <omp.h>
typedef uint64_t u64;
typedef uint32_t u32;
static const u64 P = (1ULL << 31) - 1;
static inline u64 red(u64 t) { t = (t & P) + (t >> 31); t = (t & P) + (t >> 31); return t >= P ? t - P : t; }
static u64 inverse(u64 a) { u64 r = 1; for (u64 e = P - 2; e; e >>= 1, a = red(a * a)) if (e & 1) r = red(r * a); return r; }
static inline u64 mix(u64 x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
[[noreturn]] static void fail(const char *s) { printf("FAIL %s\n", s); exit(1); }

static int N, W1, W2, RK, DIM;
static u64 seed = 1, fact[64], ifact[64];
struct Letter {                                  // k = 0 ghost, 1 the letter b, 2 a generator t_a that is summed over
    int k, m, n;
    bool operator==(const Letter &o) const { return k == o.k && m == o.m && n == o.n; }
};
typedef std::vector<Letter> Word;
typedef std::vector<Word> Traces;
struct Term { long c; Traces t; };
typedef std::vector<u32> Row;

// ---- projection of a product of traces ---------------------------------------------------------------------------------
static std::vector<u64> value;                   // random number of each matrix entry of each letter
static int ghosts;                               // entries with a smaller number are odd
static int entry(const Letter &l, int i, int j) { return ((l.k * (W1 + 2) + l.m) * (W2 + 2) + l.n) * N * N + i * N + j; }

static void project(const Term &T, u32 *x, size_t K, u64 salt, bool cartan = false) {
    static thread_local int next[32], ix[32], e[32], trace[32];
    static thread_local Letter L[32];
    int n = 0;
    for (auto &w : T.t) { int s = n; for (size_t i = 0; i < w.size(); i++) { L[n] = w[i]; trace[n] = (int)(&w - &T.t[0]); next[n] = i + 1 < w.size() ? n + 1 : s; n++; } }
    u64 plus = T.c >= 0 ? (u64)T.c % P : P - (u64)(-T.c) % P, minus = plus % P ? P - plus % P : 0;
    plus %= P;
    auto leaf = [&](bool neg) {
        int v[32], len = 0;
        u64 h = salt;
        for (int i = 0; i < n; i++) {
            int y = e[i];
            h += value[y];
            if (y < ghosts) {                    // order the ghosts; equal ones give zero
                int p = len++;
                while (p && v[p - 1] > y) { v[p] = v[p - 1]; p--; neg = !neg; }
                if (p && v[p - 1] == y) return;
                v[p] = y;
            }
        }
        h = mix(h);
        for (int q = 0; q < 4; q++) {
            u64 a = mix(h + q);
            size_t j = (size_t)(((a >> 32) * (u64)K) >> 32);
            x[j] = (u32)red(x[j] + red((neg ? minus : plus) * ((a & P) % P)));
        }
    };
    // symplectic matrices (A, B; C, -A^T) with B, C symmetric: the independent entry and its sign
    auto place = [&](const Letter &l, int a, int b, bool &neg) {
        if (a >= RK && b >= RK) { neg = !neg; int c = a - RK; a = b - RK; b = c; }
        else if (a < RK && b >= RK) { if (a > b - RK) { int c = a; a = b - RK; b = c + RK; } }
        else if (a >= RK && b < RK) { if (a - RK > b) { int c = a - RK; a = b + RK; b = c; } }
        return entry(l, a, b);
    };
    if (cartan) {                                // diagonal matrices: one index for each trace
        long total = 1;
        for (size_t i = 0; i < T.t.size(); i++) total *= N;
        for (long q = 0; q < total; q++) {
            long z = q;
            int index[32];
            for (size_t i = 0; i < T.t.size(); i++) { index[i] = (int)(z % N); z /= N; }
            bool neg = false;
            for (int i = 0; i < n; i++) { ix[i] = index[trace[i]]; e[i] = place(L[i], ix[i], ix[i], neg); }
            leaf(neg);
        }
        return;
    }
    long total = 1;
    for (int i = 0; i < n; i++) total *= N;
    for (long q = 0; q < total; q++) {
        long z = q;
        for (int i = 0; i < n; i++) { ix[i] = (int)(z % N); z /= N; }
        bool neg = false;
        for (int i = 0; i < n; i++) e[i] = place(L[i], ix[i], ix[next[i]], neg);
        leaf(neg);
    }
}

// ---- operations on products of traces ----------------------------------------------------------------------------------
static Traces put(const Traces &t, size_t w, size_t i, const Letter &a, const Letter &b) {
    Traces q = t; q[w][i] = a; q[w].insert(q[w].begin() + i + 1, b); return q;
}
static void tree(const Traces &t, std::vector<Term> &o) {
    int sg = 1;
    for (size_t w = 0; w < t.size(); w++) for (size_t i = 0; i < t[w].size(); i++) {
        Letter l = t[w][i];
        for (int m = 0; m <= l.m; m++) for (int n = 0; n <= l.n; n++) {
            Letter a{0, m, n}, c{l.k, l.m - m, l.n - n};
            if (!(m + n) || (!l.k && !(c.m + c.n))) continue;
            o.push_back({-sg, put(t, w, i, a, c)});
            if (l.k) o.push_back({sg, put(t, w, i, c, a)});
        }
        if (!l.k) sg = -sg;
    }
}
static void raise(const Traces &t, std::vector<Term> &o) {           // rotation from the weight (w1,w2) to (w1-1,w2+1)
    for (size_t w = 0; w < t.size(); w++) for (size_t i = 0; i < t[w].size(); i++) {
        Letter l = t[w][i];
        if (l.m) { Traces q = t; q[w][i] = {l.k, l.m - 1, l.n + 1}; o.push_back({l.n + 1, q}); }
    }
}
// Taylor coefficient of the divided difference exp[z p + w q, z(p+q), w(p+q)]: the integral over u2, u3 >= 0, u2+u3 <= 1 of
// (1-u3)^k1 u2^l1 u3^k2 (1-u2)^l2, where k, l are the numbers of derivatives that the first and second output take
static u64 moment(int k1, int k2, int l1, int l2) {
    u64 s = 0;
    auto binom = [](int n, int k) { return red(red(fact[n] * ifact[k]) * ifact[n - k]); };
    for (int i = 0; i <= k1; i++) for (int j = 0; j <= l2; j++) {
        int a = l1 + j, b = k2 + i;
        u64 t = red(red(binom(k1, i) * binom(l2, j)) * red(red(fact[a] * fact[b]) * ifact[a + b + 2]));
        s = red(s + ((i + j) & 1 ? P - t : t));
    }
    return s;
}
static int odd(const Word &w, size_t a, size_t b) { int s = 0; for (size_t i = a; i < b; i++) s += w[i].k == 0; return s & 1; }
// contract the two letters t_a with sum_a t_a x t_a = -P; the 1/N term drops out, because one of them sits in a commutator
static int reverse(Word &w) {                    // the symplectic transpose of a product of letters, returns its sign
    int c = 0;
    for (auto &l : w) c += l.k == 0;
    std::reverse(w.begin(), w.end());
    return ((c * (c - 1) / 2) & 1) != (w.size() & 1) ? -1 : 1;
}
static int contract(const Traces &q, Traces &out, bool second, int label = 0) {      // the label is kept in m
    std::vector<std::pair<size_t, size_t>> at;
    for (size_t i = 0; i < q.size(); i++) for (size_t j = 0; j < q[i].size(); j++) if (q[i][j].k == 2 && q[i][j].m == label) at.push_back({i, j});
    size_t i1 = at[0].first, j1 = at[0].second, i2 = at[1].first, j2 = at[1].second;
    const Word &z = q[i1], &v = q[i2];
    int s;
    out.clear();
    if (i1 == i2) {                              // tr(X t Y t Z) -> tr(X Z) tr(Y)
        Word x(z.begin(), z.begin() + j1), y(z.begin() + j1 + 1, z.begin() + j2);
        x.insert(x.end(), z.begin() + j2 + 1, z.end());
        s = odd(z, j1 + 1, j2) && odd(z, j2 + 1, z.size()) ? 1 : -1;
        if (second) {                            // - tr(X Y^tau Z)
            s = -reverse(y);
            x.assign(z.begin(), z.begin() + j1);
            x.insert(x.end(), y.begin(), y.end());
            x.insert(x.end(), z.begin() + j2 + 1, z.end());
            for (size_t i = 0; i < q.size(); i++) out.push_back(i == i1 ? x : q[i]);
        } else for (size_t i = 0; i < q.size(); i++) if (i == i1) { out.push_back(x); out.push_back(y); } else out.push_back(q[i]);
    } else {                                     // tr(X t Z) tr(Y t Y') -> tr(X Y'Y Z)
        Word y(v.begin() + j2 + 1, v.end());
        y.insert(y.end(), v.begin(), v.begin() + j2);
        s = odd(v, j2 + 1, v.size()) && odd(v, 0, j2) ? 1 : -1;
        int between = 0;
        for (size_t i = i1 + 1; i < i2; i++) between += odd(q[i], 0, q[i].size());
        if (odd(y, 0, y.size()) && (between + odd(z, j1 + 1, z.size())) & 1) s = -s;
        if (second) s = -s * reverse(y);
        Word x(z.begin(), z.begin() + j1);
        x.insert(x.end(), y.begin(), y.end());
        x.insert(x.end(), z.begin() + j1 + 1, z.end());
        for (size_t i = 0; i < q.size(); i++) if (i == i1) out.push_back(x); else if (i != i2) out.push_back(q[i]);
    }
    Traces keep;
    for (auto &w : out) { if (w.size() == 1) return 0; if (w.empty()) s *= N; else keep.push_back(w); }
    out = keep;
    return s;
}
static void one_loop(const Traces &t, std::vector<Term> &o) {
    std::vector<std::pair<size_t, size_t>> place;
    Word F;
    for (size_t i = 0; i < t.size(); i++) for (size_t j = 0; j < t[i].size(); j++) { place.push_back({i, j}); F.push_back(t[i][j]); }
    int n = (int)F.size();
    // in ad_A ad_B the letter p1 becomes t_a and p2 becomes [y,[x,t_a]], where x, y are the two outputs
    for (int p1 = 0; p1 < n; p1++) for (int p2 = 0; p2 < n; p2++) {
        if (p1 == p2 || (!F[p1].k && !F[p2].k)) continue;
        int ghost = !F[p1].k ? p1 : !F[p2].k ? p2 : -1, sign = -1, before = 0;
        for (int q = 0; q < ghost; q++) if (!F[q].k) sign = -sign;
        for (int q = 0; q < p2; q++) if (q != p1 && !F[q].k) before++;
        Letter a = F[p1], c = F[p2];
        for (int i = 0; i <= a.m; i++) for (int j = 0; j <= a.n; j++) for (int k = 0; k <= c.m; k++) for (int l = 0; l <= c.n; l++) {
            u64 w = moment(i + j, k + l, a.m - i + a.n - j, c.m - k + c.n - l);
            for (int y : {i, j, k, l, a.m - i, a.n - j, c.m - k, c.n - l}) w = red(w * ifact[y]);
            if (ghost >= 0) w = red(w * inverse(2));
            for (int m = 0; m < 2; m++) {
                Letter x{0, i + k + 1 - m, j + l + m}, y{ghost >= 0 ? 0 : 1, a.m - i + c.m - k + m, a.n - j + c.n - l + 1 - m};
                if (!(x.m + x.n) || (!y.k && !(y.m + y.n))) continue;
                u64 v = red(red(w * red(fact[x.m] * fact[x.n])) * red(fact[y.m] * fact[y.n]));
                static const int word[4][4] = {{1, 1, 0, 2}, {-1, 1, 2, 0}, {-1, 0, 2, 1}, {1, 2, 0, 1}};    // 0: x, 1: y, 2: t
                for (auto &u : word) {
                    Traces q = t, out;
                    q[place[p1].first][place[p1].second] = {2, 0, 0};
                    Word three;
                    int px = 0, py = 0;
                    for (int s = 1; s < 4; s++) { three.push_back(u[s] == 0 ? x : u[s] == 1 ? y : Letter{2, 0, 0}); if (u[s] == 0) px = s; if (u[s] == 1) py = s; }
                    Word &z = q[place[p2].first];
                    size_t at = place[p2].second;
                    z.erase(z.begin() + at);
                    z.insert(z.begin() + at, three.begin(), three.end());
                    for (bool second : {false, true}) {
                        int s = sign * u[0] * (m ? -1 : 1) * contract(q, out, second);
                        if (!y.k && py < px) s = -s;
                        if (y.k && before % 2) s = -s;
                        if (s) o.push_back({(long)v * s, out});
                    }
                }
            }
        }
    }
}

// collect equal products of traces: rotate each word and order the words, with signs
static void collect(std::vector<Term> &o) {
    auto less = [](const Letter &a, const Letter &b) { return a.k != b.k ? a.k < b.k : a.m != b.m ? a.m < b.m : a.n < b.n; };
    auto before = [&](const Word &a, const Word &b) {
        return a.size() != b.size() ? a.size() < b.size() : std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end(), less);
    };
    auto smaller = [&](const Traces &a, const Traces &b) { return std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end(), before); };
    std::map<Traces, u64, decltype(smaller)> sum(smaller);
    for (auto &t : o) {
        bool neg = false;
        for (auto &w : t.t) {
            Word best = w;
            bool flip = false;
            for (size_t r = 1; r < w.size(); r++) {
                Word v(w.begin() + r, w.end());
                v.insert(v.end(), w.begin(), w.begin() + r);
                if (before(v, best)) { best = v; flip = odd(w, 0, r) && odd(w, r, w.size()); }
            }
            w = best;
            neg ^= flip;
        }
        for (size_t i = 1; i < t.t.size(); i++) for (size_t j = i; j && before(t.t[j], t.t[j - 1]); j--) {
            if (odd(t.t[j], 0, t.t[j].size()) && odd(t.t[j - 1], 0, t.t[j - 1].size())) neg = !neg;
            std::swap(t.t[j], t.t[j - 1]);
        }
        u64 c = t.c >= 0 ? (u64)t.c % P : P - (u64)(-t.c) % P;
        u64 &s = sum[t.t];
        s = red(s + (neg ? P - c : c));
    }
    o.clear();
    for (auto &x : sum) if (x.second) o.push_back({(long)x.second, x.first});
}

// ---- elimination with pivots in the first KP columns; the rows without a pivot are marked ----------------------------------
static size_t eliminate(std::vector<Row> &D, size_t KP, std::vector<char> *pivot = nullptr) {
    size_t n = D.size(), rank = 0;
    if (pivot) pivot->assign(n, 0);
    if (!n) return 0;
    const size_t K = D[0].size(), BL = 64, CH = 2048;
    auto axpy = [&](u32 *x, const u32 *y, u64 f) { for (size_t j = 0; j < K; j++) x[j] = (u32)red(x[j] + f * y[j]); };
    for (size_t s = 0; s < n; s += BL) {
        size_t e = std::min(n, s + BL);
        std::vector<size_t> pr, pc;
        for (size_t i = s; i < e; i++) {
            for (size_t k = 0; k < pr.size(); k++) if (u64 f = D[i][pc[k]]) axpy(D[i].data(), D[pr[k]].data(), P - f);
            size_t p = 0;
            while (p < KP && !D[i][p]) p++;
            if (p == KP) continue;
            u64 iv = inverse(D[i][p]);
            for (auto &y : D[i]) y = (u32)red(y * iv);
            for (size_t k = 0; k < pr.size(); k++) if (u64 f = D[pr[k]][p]) axpy(D[pr[k]].data(), D[i].data(), P - f);
            pr.push_back(i); pc.push_back(p); rank++;
            if (pivot) (*pivot)[i] = 1;
        }
        size_t m = pr.size();
        if (!m) continue;
        #pragma omp parallel for schedule(dynamic, 8) if ((n - e) * K * m > 2000000)
        for (size_t i = e; i < n; i++) {
            u64 f[BL], acc[CH];
            bool any = false;
            for (size_t k = 0; k < m; k++) { u64 a = D[i][pc[k]]; f[k] = a ? P - a : 0; any |= a != 0; }
            if (!any) continue;
            for (size_t o = 0; o < K; o += CH) {
                size_t w = std::min(CH, K - o);
                u32 *x = D[i].data() + o;
                for (size_t j = 0; j < w; j++) acc[j] = x[j];
                for (size_t k = 0; k < m; k++) if (u64 g = f[k]) {
                    const u32 *y = D[pr[k]].data() + o;
                    for (size_t j = 0; j < w; j++) { u64 t = g * y[j]; acc[j] += (t & P) + (t >> 31); }
                }
                for (size_t j = 0; j < w; j++) x[j] = (u32)red(acc[j]);
            }
        }
    }
    return rank;
}

// ---- numbers of singlets from characters -----------------------------------------------------------------------------------
static const int G = 36;                         // colour weights modulo G; at most 16 letters occur, so nothing wraps around
typedef std::vector<long> Character;             // in the basis of simple roots, N-1 numbers modulo G
typedef std::vector<int> Weight;
static size_t size;                              // G^(N-1)
static std::vector<Weight> adjoint;
static std::vector<Character> exterior, symmetric;
static Character density;
static Character unit() { Character a(size, 0); a[0] = 1; return a; }
static size_t sum(size_t i, size_t j) {          // of two weights
    size_t s = 0;
    for (size_t p = 1; p < size; p *= G, i /= G, j /= G) s += (i % G + j % G) % G * p;
    return s;
}
static Character shift(const Character &a, const Weight &w) {
    Character b(size, 0);
    size_t j = 0;
    for (int k = RK - 1; k >= 0; k--) j = j * G + (w[k] + G) % G;
    for (size_t i = 0; i < size; i++) if (a[i]) b[sum(i, j)] = a[i];
    return b;
}
static std::vector<Character> powers(bool ext, int top) {
    std::vector<Character> E(top + 1, Character(size, 0));
    E[0] = unit();
    auto step = [&](int k, const Weight &w) { auto s = shift(E[k - 1], w); for (size_t i = 0; i < size; i++) E[k][i] += s[i]; };
    for (auto &w : adjoint) if (ext) for (int k = top; k; k--) step(k, w); else for (int k = 1; k <= top; k++) step(k, w);
    return E;
}
static Character times(const Character &a, const Character &b) {
    Character c(size, 0);
    std::vector<size_t> at;
    for (size_t j = 0; j < size; j++) if (b[j]) at.push_back(j);
    for (size_t i = 0; i < size; i++) if (a[i]) for (size_t j : at) c[sum(i, j)] += a[i] * b[j];
    return c;
}
static size_t singlets(const Word &letters) {    // the letters are sorted
    static std::map<std::vector<int>, size_t> known;
    std::vector<int> key;
    for (size_t i = 0, j; i < letters.size(); i = j) {
        for (j = i; j < letters.size() && letters[j] == letters[i]; j++) {}
        key.push_back((letters[i].k ? 100 : 0) + (int)(j - i));
    }
    std::sort(key.begin(), key.end());
    auto it = known.find(key);
    if (it != known.end()) return it->second;
    Character a = density;
    for (int x : key) a = times(a, x >= 100 ? symmetric[x - 100] : exterior[x]);
    int weyl = RK == 1 ? 2 : 8;
    if (a[0] % weyl) fail("characters");
    return known[key] = a[0] / weyl;
}
static std::vector<Word> contents(int w1, int w2, int r, int b) {     // sets of letters of a given weight
    std::vector<Word> C;
    Word cur;
    auto rec = [&](auto &&self, int k, int m0, int n0, int x, int y, int r, int b) -> void {
        if (!r && !b) { if (!x && !y) C.push_back(cur); return; }
        if (x < b || y < b || x + y < r + 2 * b) return;
        if (!k && !r) { self(self, 1, 0, 0, x, y, 0, b); return; }
        for (int m = m0; m + k <= x; m++) for (int n = m == m0 ? n0 : 0; n + k <= y; n++) {
            Letter l{k, m, n};
            if (!k && (!(m + n) || std::count(cur.begin(), cur.end(), l) >= DIM)) continue;
            cur.push_back(l);
            self(self, k, m, n, x - m - k, y - n - k, k ? r : r - 1, k ? b - 1 : b);
            cur.pop_back();
        }
    };
    if (w1 >= 0 && w2 >= 0 && r >= 0 && b >= 0 && r + b) rec(rec, 0, 0, 0, w1, w2, r, b);
    return C;
}
static size_t highest(int r, int b) {            // number of singlets that are highest weights of the rotations
    size_t s = 0;
    for (auto &c : contents(W1, W2, r, b)) s += singlets(c);
    for (auto &c : contents(W1 - 1, W2 + 1, r, b)) s -= singlets(c);
    return s;
}

// ---- a basis of the highest weight singlets, given by the projections of d, of D and of the restriction to the Cartan subalgebra
static const size_t KC = 600;                    // width of the projection of the restriction to diagonal matrices
static void (*charge[3])(const Traces &, std::vector<Term> &) = {tree, one_loop, nullptr};       // the third is set by two_loop.cpp
static std::vector<Row> build(int r, int b, size_t expected, size_t K0, size_t K1, size_t K2 = 0) {
    double start = omp_get_wtime();
    auto C = contents(W1, W2, r, b);
    size_t nc = C.size();
    std::vector<std::vector<Traces>> S(nc);
    std::vector<size_t> want(nc);
    for (size_t q = 0; q < nc; q++) want[q] = singlets(C[q]);
    int n = r + b;
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t q = 0; q < nc; q++) {
        size_t D = want[q], K = 2 * D + 24;
        if (!D) continue;
        u64 g = mix(seed * 7919 + q) | 1;
        auto rnd = [&]() { g ^= g << 13; g ^= g >> 7; g ^= g << 17; return g; };
        std::vector<Row> R;
        std::vector<size_t> pc;
        for (long tries = 0; R.size() < D;) {
            if (++tries > 400000) fail("traces do not span");
            Word L = C[q];
            for (int i = n - 1; i > 0; i--) std::swap(L[i], L[rnd() % (i + 1)]);
            Traces t;
            bool good = true;
            for (int i = 0; i < n;) {
                int left = n - i, k = left < 2 ? 0 : 2 + (int)(rnd() % (left - 1));
                if (left < 2) { good = false; break; }
                if (left - k == 1) continue;
                t.push_back(Word(L.begin() + i, L.begin() + i + k));
                i += k;
            }
            if (!good) continue;
            Row x(K, 0);
            project({1, t}, x.data(), K, 11);
            for (size_t k = 0; k < R.size(); k++) if (u64 f = x[pc[k]]) for (size_t j = 0; j < K; j++) x[j] = (u32)red(x[j] + (P - f) * R[k][j]);
            size_t p = 0;
            while (p < K && !x[p]) p++;
            if (p == K) continue;
            u64 iv = inverse(x[p]);
            for (auto &y : x) y = (u32)red(y * iv);
            R.push_back(x); pc.push_back(p); S[q].push_back(t);
        }
    }
    std::map<std::vector<int>, std::vector<Traces>> group;           // the rotations preserve the set of the total degrees
    for (size_t q = 0; q < nc; q++) {
        std::vector<int> s;
        for (auto &l : C[q]) s.push_back(l.k * 100 + l.m + l.n);
        std::sort(s.begin(), s.end());
        auto &g = group[s];
        g.insert(g.end(), S[q].begin(), S[q].end());
    }
    std::vector<Row> H;
    for (auto &g : group) {
        auto &T = g.second;
        size_t D = T.size(), K = D + D / 6 + 60;
        if (!D) continue;
        std::vector<Row> M(D);
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < D; i++) {
            M[i].assign(K + K0 + K1 + K2 + KC, 0);
            std::vector<Term> q;
            raise(T[i], q);
            for (auto &t : q) project(t, M[i].data(), K, 22);
            q.clear();
            if (K0) { charge[0](T[i], q); collect(q); }
            for (auto &t : q) project(t, M[i].data() + K, K0, 33);
            q.clear();
            if (K1) { charge[1](T[i], q); collect(q); }
            for (auto &t : q) project(t, M[i].data() + K + K0, K1, 33);
            q.clear();
            if (K2) { charge[2](T[i], q); collect(q); }
            for (auto &t : q) project(t, M[i].data() + K + K0 + K1, K2, 33);
            project({1, T[i]}, M[i].data() + K + K0 + K1 + K2, KC, 44, true);
        }
        std::vector<char> pivot;
        eliminate(M, K, &pivot);
        for (size_t i = 0; i < D; i++) if (!pivot[i]) H.push_back(Row(M[i].begin() + K, M[i].end()));
    }
    if (H.size() != expected) fail("number of highest weights");
    if (getenv("TIMES")) fprintf(stderr, "r %d b %d: %zu of %zu, %.0f s\n", r, b, H.size(), std::accumulate(want.begin(), want.end(), (size_t)0), omp_get_wtime() - start);
    return H;
}

int main(int argc, char **argv) {
    if (argc < 4) fail("usage: symplectic N w1 w2 [first b, last b] [seed]");
    N = atoi(argv[1]); W1 = atoi(argv[2]); W2 = atoi(argv[3]);
    RK = N / 2; DIM = N * (N + 1) / 2;
    if ((N != 2 && N != 4) || W1 < 0 || W1 > W2 || W1 + W2 > 16) fail("arguments");
    int b0 = argc > 5 ? atoi(argv[4]) : 0, b1 = argc > 5 ? atoi(argv[5]) : W1;
    if (argc > 6) seed = atol(argv[6]);
    const bool part = argc > 8;
    const int r0 = part ? atoi(argv[7]) : 0, r1 = part ? atoi(argv[8]) : W1 + W2;
    if (part && b0 != b1) fail("arguments");
    fact[0] = ifact[0] = 1;
    for (int i = 1; i < 64; i++) { fact[i] = red(fact[i - 1] * i); ifact[i] = inverse(fact[i]); }
    ghosts = (W1 + 2) * (W2 + 2) * N * N;
    value.resize(2 * ghosts);
    for (size_t i = 0; i < value.size(); i++) value[i] = mix(seed * 1000003 + i);
    size = 1;
    for (int i = 0; i < RK; i++) size *= G;
    for (int s : {1, -1}) {                      // in the simple roots e1-e2, 2e2, or 2e1 for N = 2
        if (RK == 1) adjoint.push_back({s});
        else for (Weight w : {Weight{1, 0}, Weight{1, 1}, Weight{2, 1}, Weight{0, 1}}) { for (int &x : w) x *= s; adjoint.push_back(w); }
    }
    const size_t roots = adjoint.size();
    for (int i = 0; i < RK; i++) adjoint.push_back(Weight(RK, 0));
    exterior = powers(true, DIM);
    symmetric = powers(false, 10);
    density = unit();
    for (size_t q = 0; q < roots; q++) { auto s = shift(density, adjoint[q]); for (size_t i = 0; i < size; i++) density[i] -= s[i]; }

    std::map<std::pair<int, int>, size_t> num, rank_d, rank_D, rank_C;
    std::map<int, std::vector<Row>> image, image_before;             // images of d by r, for this b and the last one
    int top = W1 + W2;
    for (int b = std::max(0, b0 - 1); b <= std::min(b1, W1); b++) for (int r = 0; r <= top + 1; r++) num[{r, b}] = highest(r, b);
    auto width = [&](int r, int b) { size_t h = num.count({r, b}) ? num[{r, b}] : 0; return h ? h + h / 4 + 80 : 0; };
    for (int b = part ? b0 : std::max(0, b0 - 1); b <= std::min(b1, W1); b++) {
        image_before.swap(image);
        image.clear();
        for (int r = r0; r <= std::min(r1, top); r++) {
            size_t h = num[{r, b}], K0 = width(r + 1, b), K1 = b >= b0 && b && !part ? width(r + 1, b - 1) : 0;
            if (!h) continue;
            auto A = build(r, b, h, K0, K1);
            auto &I = image[r];
            if (K0) for (auto &x : A) I.push_back(Row(x.begin(), x.begin() + K0));
            std::vector<char> pivot;
            size_t rd = rank_d[{r, b}] = eliminate(A, K0, &pivot);
            std::vector<Row> C;                  // the restriction of the cocycles
            for (size_t i = 0; i < A.size(); i++) if (!pivot[i]) C.push_back(Row(A[i].begin() + K0 + K1, A[i].end()));
            rank_C[{r, b}] = eliminate(C, KC);
            if (rank_C[{r, b}] > KC - 20) fail("width of the restriction");
            if (!K1) continue;
            auto B = image_before[r];            // in the space of (r+1,b-1): the image of d, then D on the cocycles
            size_t rb = eliminate(B, K1);
            for (size_t i = 0; i < A.size(); i++) if (!pivot[i]) B.push_back(Row(A[i].begin() + K0, A[i].begin() + K0 + K1));
            rank_D[{r, b}] = eliminate(B, K1) - rb;
            if (rb != rank_d[{r, b - 1}] || rd > h) fail("ranks");
        }
    }
    if (part) {
        for (auto &x : rank_d) printf("rank %d %d  %zu of %zu, restriction of the kernel %zu\n", x.first.first, x.first.second, x.second, num[x.first], rank_C[x.first]);
        return 0;
    }
    auto get = [](std::map<std::pair<int, int>, size_t> &m, int r, int b) { auto i = m.find({r, b}); return i == m.end() ? 0L : (long)i->second; };
    for (int b = b0; b <= std::min(b1, W1); b++) for (int r = 0; r <= top; r++) if (long h = num[{r, b}]) {
        long t = h - get(rank_d, r, b) - get(rank_d, r - 1, b);
        printf("%d %d  %ld %ld %ld ", r, b, h, t, get(rank_C, r, b));
        if (b < W1 && b == b1) printf("?\n");                        // the next b was not computed
        else printf("%ld\n", t - get(rank_D, r, b) - get(rank_D, r - 1, b + 1));
    }
    return 0;
}
