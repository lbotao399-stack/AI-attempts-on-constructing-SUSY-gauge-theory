// SU(3): the lists on the Cartan subalgebra, and the one-loop charge on them by formula (3) of localization.md.
//
//   lists3 w1 w2
//
// The letters are the jets of the eigenvalues x_k and g_k, k = 1..3, with x_3 = -x_1-x_2 and g_3 = -g_1-g_2, divided by m! n!.
// For the invariants P = sum x_k^d, d = 2, 3, the lists are products of jets of
//     A_d = P(x),   B_{d,i} = P_a(x) d_i g^a,   C_d = P_{ab}(x) d_1 g^a d_2 g^b .
// The program prints, for each number r of ghosts and b of letters x, the dimension of the span of the lists and the dimension of
// the cohomology of the charge on it. Ranks are taken modulo 2^61-1.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
typedef uint64_t u64;
typedef unsigned __int128 u128;
static const u64 P = (1ULL << 61) - 1;
static u64 mul(u64 a, u64 b) { u128 t = (u128)a * b; u64 r = (u64)(t & P) + (u64)(t >> 61); return r >= P ? r - P : r; }
static u64 add(u64 a, u64 b) { u64 r = a + b; return r >= P ? r - P : r; }
static u64 num(long a) { return a >= 0 ? (u64)a : P - (u64)(-a); }
static u64 inverse(u64 a) { u64 r = 1; for (u64 e = P - 2; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
static u64 mix(u64 x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
static int W1, W2;
// a monomial is a string of sorted odd letters and a string of sorted even letters
typedef std::pair<std::string, std::string> Mono;
struct Hash { size_t operator()(const Mono &m) const { return std::hash<std::string>()(m.first + '\xff' + m.second); } };
typedef std::unordered_map<Mono, u64, Hash> Poly;
static char letter(int k, int m, int n) { return (char)((m * (W2 + 2) + n) * 2 + k); }

static Poly times(const Poly &a, const Poly &b) {
    Poly r;
    for (auto &x : a) for (auto &y : b) {
        std::string o = x.first.first;
        bool neg = false, zero = false;
        for (char c : y.first.first) {
            size_t p = o.size();
            while (p && o[p - 1] > c) { p--; neg = !neg; }
            if (p && o[p - 1] == c) { zero = true; break; }
            o.insert(o.begin() + p, c);
        }
        if (zero) continue;
        std::string e = x.first.second + y.first.second;
        std::sort(e.begin(), e.end());
        u64 c = mul(x.second, y.second), &s = r[{o, e}];
        s = add(s, neg && c ? P - c : c);
    }
    for (auto i = r.begin(); i != r.end();) i = i->second ? std::next(i) : r.erase(i);
    return r;
}
static void plus(Poly &a, const Poly &b, long c) { for (auto &x : b) { u64 &s = a[x.first]; s = add(s, mul(num(c), x.second)); if (!s) a.erase(x.first); } }

// The generators are first written as polynomials in the letters x_1, x_2, g_1, g_2 at one point with their derivatives of low
// order, and then differentiated: d/dz of a letter with divided derivatives multiplies by the new exponent.
static Poly derive(const Poly &p, int i) {
    Poly r;
    auto next = [&](char ch, long &f) { int v = (unsigned char)ch, k = v & 1, m = (v >> 1) / (W2 + 2), n = (v >> 1) % (W2 + 2); f = i ? n + 1 : m + 1; return letter(k, m + !i, n + i); };
    for (auto &t : p) for (int odd = 0; odd < 2; odd++) {
        const std::string &s = odd ? t.first.first : t.first.second;
        for (size_t j = 0; j < s.size(); j++) {
            long f;
            char c = next(s[j], f);
            Poly head, tail, one;                // keep the place of an odd letter
            head[{odd ? s.substr(0, j) : t.first.first, odd ? t.first.second : s.substr(0, j) + s.substr(j + 1)}] = mul(t.second, num(f));
            one[odd ? Mono{std::string(1, c), ""} : Mono{"", std::string(1, c)}] = 1;
            tail[{odd ? s.substr(j + 1) : "", ""}] = 1;
            plus(r, times(times(head, one), tail), 1);
        }
    }
    return r;
}
static Poly eigen(int k, int m, int n, bool ghost) {
    Poly r;
    auto put = [&](int j, long c) { std::string s(1, letter(j, m, n)); r[ghost ? Mono{s, ""} : Mono{"", s}] = num(c); };
    if (k < 2) put(k, 1); else { put(0, -1); put(1, -1); }
    return r;
}
struct Kind { int d, type, w1, w2, r, b; };      // type 0: A, 1: B_1, 2: B_2, 3: C
static const Kind kinds[8] = {{2, 0, 2, 2, 0, 2}, {3, 0, 3, 3, 0, 3}, {2, 1, 2, 1, 1, 1}, {2, 2, 1, 2, 1, 1},
                              {3, 1, 3, 2, 1, 2}, {3, 2, 2, 3, 1, 2}, {2, 3, 1, 1, 2, 0}, {3, 3, 2, 2, 2, 1}};
static std::map<std::vector<int>, Poly> E, DE;   // jets of the generators and of their images
static void generators() {
    Poly g[8], h[8];
    auto x = [](int k) { return eigen(k, 0, 0, false); };
    auto c = [](int k, int i) { return eigen(k, i == 1, i == 2, true); };
    for (int k = 0; k < 3; k++) {
        plus(g[0], times(x(k), x(k)), 1); plus(g[1], times(times(x(k), x(k)), x(k)), 1);
        for (int i = 1; i <= 2; i++) { plus(g[1 + i], times(x(k), c(k, i)), 2); plus(g[3 + i], times(times(x(k), x(k)), c(k, i)), 3); }
        plus(g[6], times(c(k, 1), c(k, 2)), 2); plus(g[7], times(times(x(k), c(k, 1)), c(k, 2)), 6);
    }
    for (int k = 0; k < 3; k++) for (int l = k + 1; l < 3; l++) {     // the root x_k - x_l; p_alpha = 2 and 3 (x_k + x_l)
        Poly dx[3], dc[3], sum = x(k), sc[3];
        plus(sum, x(l), 1);
        for (int i = 1; i <= 2; i++) {
            dx[i] = eigen(k, i == 1, i == 2, false); plus(dx[i], eigen(l, i == 1, i == 2, false), -1);
            dc[i] = c(k, i); plus(dc[i], c(l, i), -1);
            sc[i] = c(k, i); plus(sc[i], c(l, i), 1);
        }
        Poly bracket = times(dx[1], dc[2]), cc = times(dc[1], dc[2]);                        // {x_a, g_a}  and  {g_a, g_a}/2
        plus(bracket, times(dx[2], dc[1]), -1);
        plus(h[0], bracket, -2); plus(h[1], times(sum, bracket), -3);
        for (int i = 1; i <= 2; i++) {
            Poly dcc = derive(cc, i - 1);
            plus(h[1 + i], dcc, 2); plus(h[3 + i], times(sum, dcc), 3); plus(h[3 + i], times(sc[i], bracket), 3);
        }
        Poly d1 = derive(cc, 0), d2 = derive(cc, 1);
        plus(h[7], times(d1, sc[2]), 3); plus(h[7], times(sc[1], d2), -3);
    }
    for (int t = 0; t < 8; t++) {
        Poly a = g[t], b = h[t];
        for (int m = 0; m + kinds[t].w1 <= W1; m++, a = derive(a, 0), b = derive(b, 0)) {
            Poly p = a, q = b;
            for (int n = 0; n + kinds[t].w2 <= W2; n++, p = derive(p, 1), q = derive(q, 1)) { E[{t, m, n}] = p; DE[{t, m, n}] = q; }
        }
    }
}
typedef std::vector<std::vector<int>> List;
static std::vector<List> lists(int r, int b) {
    std::vector<List> out;
    List cur, all;
    for (auto &e : E) all.push_back(e.first);
    auto rec = [&](auto &&self, size_t i, int x, int y, int r, int b) -> void {
        if (!x && !y) { if (!r && !b) out.push_back(cur); return; }
        for (size_t k = i; k < all.size(); k++) {
            auto &t = kinds[all[k][0]];
            int u = x - t.w1 - all[k][1], v = y - t.w2 - all[k][2];
            if (u < 0 || v < 0 || r < t.r || b < t.b) continue;
            cur.push_back(all[k]);
            self(self, t.r == 1 ? k + 1 : k, u, v, r - t.r, b - t.b);
            cur.pop_back();
        }
    };
    rec(rec, 0, W1, W2, r, b);
    return out;
}
static Poly image(const List &l, int which) {    // the product, with the charge acting on one factor
    Poly p;
    p[{"", ""}] = 1;
    int sign = 1;
    for (int j = 0; j < (int)l.size(); j++) {
        if (j < which && kinds[l[j][0]].r == 1) sign = -sign;
        p = times(p, (j == which ? DE : E)[l[j]]);
    }
    Poly q;
    plus(q, p, sign);
    return q;
}
static size_t rank(const std::vector<Poly> &R) {
    size_t n = R.size(), K = n + 20, r = 0;
    std::vector<std::vector<u64>> D(n, std::vector<u64>(K, 0));
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < n; i++) for (auto &x : R[i]) {            // random projection to n+20 components
        u64 h = 7;
        for (char c : x.first.first) h = mix(h ^ (unsigned char)c);
        h = mix(h ^ 1000);
        for (char c : x.first.second) h = mix(h ^ (unsigned char)c);
        for (size_t j = 0; j < K; j++) D[i][j] = add(D[i][j], mul(x.second, mix(h + j) & (P - 1)));
    }
    for (size_t c = 0; c < K && r < n; c++) {
        size_t p = r;
        while (p < n && !D[p][c]) p++;
        if (p == n) continue;
        std::swap(D[p], D[r]);
        u64 iv = inverse(D[r][c]);
        for (size_t j = c; j < K; j++) D[r][j] = mul(D[r][j], iv);
        #pragma omp parallel for schedule(static) if (n - r > 64)
        for (size_t i = r + 1; i < n; i++) if (u64 f = D[i][c]) for (size_t j = c; j < K; j++) D[i][j] = add(D[i][j], mul(P - f, D[r][j]));
        r++;
    }
    return r;
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    W1 = atoi(argv[1]); W2 = atoi(argv[2]);
    if (W1 < 1 || W2 < 1 || (W1 + 2) * (W2 + 2) * 2 > 255) return 2;
    generators();
    std::map<std::pair<int, int>, size_t> dim, rk;
    for (int b = 0; b <= std::min(W1, W2); b++) for (int r = 0; r <= W1 + W2 - 2 * b; r++) {
        auto L = lists(r, b);
        std::vector<Poly> V(L.size()), D(L.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < L.size(); i++) { V[i] = image(L[i], -1); for (int k = 0; k < (int)L[i].size(); k++) plus(D[i], image(L[i], k), 1); }
        dim[{r, b}] = rank(V); rk[{r, b}] = rank(D);
    }
    for (auto &x : dim) if (x.second) {
        auto k = std::make_pair(x.first.first - 1, x.first.second + 1);
        printf("%d %d  %zu %zu\n", x.first.first, x.first.second, x.second, x.second - rk[x.first] - (rk.count(k) ? rk[k] : 0));
    }
}
