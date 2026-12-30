// SU(3) on the Cartan subalgebra: the wall conditions of su3.md and the one-loop charge on their solutions.
//
//   walls w1 w2                                  with w1 <= w2; highest weights of the rotations
//
// The letters are jets, divided by m! n!, of two even functions u, v and of two ghosts, in the coordinates u = x_1 - x_2 and
// v = x_1 + x_2 of the eigenvalues with x_3 = -v. So u is the direction of a root and v is orthogonal to it.
//   M    products of an SU(2) list in the letters of u and a monomial in the letters of v
//   R    elements of M that are invariant under the permutations of the x_k; one more reflection is enough
//   D    on R: (1 + c + c^2) D_u, where D_u is the SU(2) charge on the list, and c is the cyclic permutation
// For each (r,b), r ghosts and b even letters, the program prints dim R and the dimension of the cohomology of D on R.
// Ranks are taken modulo 2^31-1.
// The lines "count" give for each b the signed number of tree classes in full colour, from characters in integers, and the
// signed number of the elements of R.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
typedef uint64_t u64;
typedef uint32_t u32;
static const u64 P = (1ULL << 31) - 1;
static inline u64 red(u64 t) { t = (t & P) + (t >> 31); t = (t & P) + (t >> 31); return t >= P ? t - P : t; }
static u64 inverse(u64 a) { u64 r = 1; for (u64 e = P - 2; e; e >>= 1, a = red(a * a)) if (e & 1) r = red(r * a); return r; }
static u64 number(long a) { a %= (long)P; return a < 0 ? a + P : a; }
static inline u64 mix(u64 x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
typedef std::vector<u32> Row;
static int W1, W2;

// ---- polynomials: a monomial is a string of sorted odd letters and a string of sorted even letters --------------------------
struct Mono { std::u16string odd, even; bool operator==(const Mono &q) const { return odd == q.odd && even == q.even; } };
struct Hash { size_t operator()(const Mono &m) const { std::hash<std::u16string> h; return h(m.odd) * 31 + h(m.even); } };
typedef std::unordered_map<Mono, u64, Hash> Poly;
static char16_t code(int k, int m, int n) { return (char16_t)((m * (W2 + 3) + n) * 2 + k); }
static void put(Poly &p, const Mono &m, u64 c) { if (!c) return; u64 &s = p[m]; s = red(s + c); if (!s) p.erase(m); }
static bool join(const Mono &a, const Mono &b, Mono &r, bool &neg) {
    r.odd = a.odd;
    for (char16_t c : b.odd) {
        size_t p = r.odd.size();
        while (p && r.odd[p - 1] > c) { p--; neg = !neg; }
        if (p && r.odd[p - 1] == c) return false;
        r.odd.insert(r.odd.begin() + p, c);
    }
    r.even = a.even + b.even;
    std::sort(r.even.begin(), r.even.end());
    return true;
}
static Poly times(const Poly &a, const Poly &b) {
    Poly r;
    Mono m;
    for (auto &x : a) for (auto &y : b) {
        bool neg = false;
        if (join(x.first, y.first, m, neg)) { u64 c = red(x.second * y.second); put(r, m, neg ? P - c : c); }
    }
    return r;
}
static void plus(Poly &a, const Poly &b, u64 c) { for (auto &x : b) put(a, x.first, red(c * x.second)); }
static Poly constant(u64 c) { Poly p; p[{u"", u""}] = c; return p; }
static Poly letter(int k, int m, int n, bool ghost) {
    Poly p;
    std::u16string s(1, code(k, m, n));
    p[ghost ? Mono{s, u""} : Mono{u"", s}] = 1;
    return p;
}
// an even derivation that maps the letter (k;m,n) to c times the letter returned by f
template <class F> static Poly derivation(const Poly &p, F f) {
    Poly r;
    for (auto &t : p) for (int odd = 0; odd < 2; odd++) {
        const std::u16string &s = odd ? t.first.odd : t.first.even;
        for (size_t j = 0; j < s.size(); j++) {
            long c;
            int k = s[j] & 1, m = (s[j] >> 1) / (W2 + 3), n = (s[j] >> 1) % (W2 + 3);
            char16_t w = f(k, m, n, c);
            if (!c) continue;
            Mono a = t.first, b, l, q;
            bool neg = false;
            std::u16string one(1, w);
            if (odd) { a.odd = s.substr(0, j); b.odd = one; l.odd = s.substr(j + 1); } else { a.even.erase(j, 1); b.even = one; }
            Mono h;
            if (!join(a, b, h, neg) || !join(h, l, q, neg)) continue;
            u64 z = red(t.second * number(c));
            put(r, q, neg ? P - z : z);
        }
    }
    return r;
}
static Poly derive(const Poly &p, int i) { return derivation(p, [&](int k, int m, int n, long &c) { c = i ? n + 1 : m + 1; return code(k, m + !i, n + i); }); }
static Poly raise(const Poly &p) { return derivation(p, [&](int k, int m, int n, long &c) { c = m ? n + 1 : 0; return m ? code(k, m - 1, n + 1) : code(k, 0, 0); }); }
static Poly substitute(const Poly &p, const long M[2][2]) {          // u -> M[0][0] u + M[0][1] v,  v -> M[1][0] u + M[1][1] v
    Poly r;
    for (auto &t : p) {
        Poly q = constant(t.second);
        for (int odd = 0; odd < 2; odd++) for (char16_t ch : odd ? t.first.odd : t.first.even) {
            Poly l;
            for (int k = 0; k < 2; k++) {
                std::u16string s(1, (char16_t)((ch & ~1) | k));
                put(l, odd ? Mono{s, u""} : Mono{u"", s}, number(M[ch & 1][k]));
            }
            q = times(q, l);
        }
        plus(r, q, 1);
    }
    return r;
}
static void project(const Poly &p, u32 *x, size_t K, u64 salt) {     // random sparse projection to K components
    for (auto &t : p) {
        u64 h = salt;
        for (char16_t c : t.first.odd) h = mix(h ^ c);
        h = mix(h ^ 65536);
        for (char16_t c : t.first.even) h = mix(h ^ c);
        for (int q = 0; q < 4; q++) {
            u64 a = mix(h + q);
            size_t j = (size_t)(((a >> 32) * (u64)K) >> 32);
            x[j] = (u32)red(x[j] + red(t.second * ((a & P) % P)));
        }
    }
}

// ---- elimination with pivots in the first KP columns; the rows with a pivot are marked ----------------------------------------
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

// ---- lists of SU(2) in the letters of u, with the charge on them -------------------------------------------------------------
typedef std::vector<int> Key;                    // weight (w1,w2), ghosts, even letters
static const int KIND[4][4] = {{2, 2, 0, 2}, {2, 1, 1, 1}, {1, 2, 1, 1}, {1, 1, 2, 0}};      // u^2, u g_1, u g_2, g_1 g_2
struct Element { Poly value, charge; };
static std::map<Key, std::vector<Element>> basis;
static void su2_lists() {
    struct Jet { int kind; int w1, w2; Poly value, charge; };
    std::vector<Jet> jets;
    Poly u = letter(0, 0, 0, false), g1 = letter(0, 1, 0, true), g2 = letter(0, 0, 1, true), s = times(g1, g2);
    Poly bracket = times(letter(0, 1, 0, false), g2);
    plus(bracket, times(letter(0, 0, 1, false), g1), P - 1);          // {u,g}
    for (int t = 0; t < 4; t++) {
        Poly g = t == 0 ? times(u, u) : t == 1 ? times(u, g1) : t == 2 ? times(u, g2) : s, d;
        if (t == 0) plus(d, bracket, P - 2);
        if (t == 1 || t == 2) d = derive(s, t - 1);
        for (int m = 0; m + KIND[t][0] <= W1; m++, g = derive(g, 0), d = derive(d, 0)) {
            Poly a = g, b = d;
            for (int n = 0; n + KIND[t][1] <= W2; n++, a = derive(a, 1), b = derive(b, 1)) jets.push_back({t, m + KIND[t][0], n + KIND[t][1], a, b});
        }
    }
    std::map<Key, std::vector<std::vector<int>>> all;
    std::vector<int> cur;
    auto rec = [&](auto &&self, size_t i, int x, int y, int r, int b) -> void {
        all[{x, y, r, b}].push_back(cur);
        for (size_t k = i; k < jets.size(); k++) {
            auto &g = jets[k];
            if (x + g.w1 > W1 || y + g.w2 > W2) continue;
            cur.push_back((int)k);
            self(self, KIND[g.kind][2] == 1 ? k + 1 : k, x + g.w1, y + g.w2, r + KIND[g.kind][2], b + KIND[g.kind][3]);
            cur.pop_back();
        }
    };
    rec(rec, 0, 0, 0, 0, 0);
    std::vector<Key> keys;
    for (auto &x : all) { keys.push_back(x.first); basis[x.first]; }
    #pragma omp parallel for schedule(dynamic)
    for (size_t q = 0; q < keys.size(); q++) {
        auto &S = all[keys[q]];
        size_t K = S.size() + 40;
        std::vector<Row> B;
        std::vector<size_t> pc;
        std::vector<Element> out;
        for (auto &l : S) {
            Poly f = constant(1), d;
            for (int k : l) f = times(f, jets[k].value);
            Row x(K, 0);
            project(f, x.data(), K, 5);
            for (size_t k = 0; k < B.size(); k++) if (u64 g = x[pc[k]]) for (size_t j = 0; j < K; j++) x[j] = (u32)red(x[j] + (P - g) * B[k][j]);
            size_t p = 0;
            while (p < K && !x[p]) p++;
            if (p == K) continue;
            u64 iv = inverse(x[p]);
            for (auto &y : x) y = (u32)red(y * iv);
            B.push_back(x); pc.push_back(p);
            bool neg = false;
            for (size_t w = 0; w < l.size(); w++) {
                Poly z = constant(1);
                for (size_t k = 0; k < l.size(); k++) z = times(z, k == w ? jets[l[k]].charge : jets[l[k]].value);
                plus(d, z, neg ? P - 1 : 1);
                if (KIND[jets[l[w]].kind][2] == 1) neg = !neg;
            }
            out.push_back({f, d});
        }
        basis[keys[q]] = out;
    }
}
static std::map<Key, std::vector<Mono>> orthogonal() {               // monomials in the letters of v
    std::map<Key, std::vector<Mono>> V;
    std::vector<std::pair<int, int>> modes;
    for (int m = 0; m <= W1; m++) for (int n = 0; n <= W2; n++) modes.push_back({m, n});
    Mono cur;
    auto even = [&](auto &&self, size_t i, int x, int y, int r, int b) -> void {
        V[{x, y, r, b}].push_back(cur);
        for (size_t k = i; k < modes.size(); k++) {
            int a = x + modes[k].first + 1, d = y + modes[k].second + 1;
            if (a > W1 || d > W2) continue;
            cur.even.push_back(code(1, modes[k].first, modes[k].second));
            self(self, k, a, d, r, b + 1);
            cur.even.pop_back();
        }
    };
    auto odd = [&](auto &&self, size_t i, int x, int y, int r) -> void {
        even(even, 0, x, y, r, 0);
        for (size_t k = i; k < modes.size(); k++) {
            int a = x + modes[k].first, d = y + modes[k].second;
            if (a > W1 || d > W2) continue;
            cur.odd.push_back(code(1, modes[k].first, modes[k].second));
            self(self, k + 1, a, d, r + 1);
            cur.odd.pop_back();
        }
    };
    odd(odd, 1, 0, 0, 0);                        // the ghost without a derivative does not occur
    return V;
}

// ---- signed numbers of invariant words in full colour at (w1,w2), for each b ---------------------------------------------------
static std::vector<long> characters(int w1, int w2) {
    const int G = 48, A = w2 + 1, B = std::min(w1, w2) + 1;            // weights modulo G; larger than any weight that occurs
    if (w1 < 0) return {};
    std::vector<std::pair<int, int>> roots = {{1, 0}, {0, 1}, {1, 1}, {G - 1, 0}, {0, G - 1}, {G - 1, G - 1}}, all = roots;
    all.push_back({0, 0}); all.push_back({0, 0});
    std::vector<long> T((size_t)(w1 + 1) * A * B * G * G, 0);
    auto at = [&](int m, int n, int b) { return T.data() + ((size_t)(m * A + n) * B + b) * G * G; };
    auto add = [&](long *x, const long *y, std::pair<int, int> r, long f) {
        for (int i = 0; i < G; i++) for (int j = 0; j < G; j++) x[(i + r.first) % G * G + (j + r.second) % G] += f * y[i * G + j];
    };
    T[0] = 1;
    for (auto &r : roots) { std::vector<long> y(T.begin(), T.begin() + G * G); add(T.data(), y.data(), r, -1); }
    for (int m = 0; m <= w1; m++) for (int n = 0; n <= w2; n++) if (m + n) for (auto &r : all) {
        for (int i = w1; i >= m; i--) for (int j = w2; j >= n; j--) for (int b = 0; b < B; b++) add(at(i, j, b), at(i - m, j - n, b), r, -1);
        if (m && n) for (int i = m; i <= w1; i++) for (int j = n; j <= w2; j++) for (int b = 1; b < B; b++) add(at(i, j, b), at(i - m, j - n, b - 1), r, 1);
    }
    std::vector<long> out;
    for (int b = 0; b < B; b++) out.push_back(*at(w1, w2, b) / 6);
    return out;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    W1 = atoi(argv[1]); W2 = atoi(argv[2]);
    if (W1 < 1 || W1 > W2) return 2;
    su2_lists();
    auto V = orthogonal();
    // twice the exchange of x_2 and x_3, and twice the cyclic permutation and its square
    static const long S[2][2] = {{1, 3}, {1, -1}}, C[2][2] = {{-1, -3}, {1, -1}}, C2[2][2] = {{-1, 3}, {-1, -1}};
    std::map<std::pair<int, int>, long> dim, rank;
    const size_t K2 = 600;
    for (int b = W1; b >= 0; b--) for (int r = 0; r <= W1 + W2 - 2 * b; r++) {
        std::vector<std::pair<const Element *, const Mono *>> M;
        for (auto &x : V) {
            auto it = basis.find({W1 - x.first[0], W2 - x.first[1], r - x.first[2], b - x.first[3]});
            if (it != basis.end()) for (auto &l : it->second) for (auto &m : x.second) M.push_back({&l, &m});
        }
        size_t n = M.size(), K1 = n + n / 4 + 80;
        if (!n) continue;
        u64 two = number(1L << (r + b));
        std::vector<Row> X(n);
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < n; i++) {
            X[i].assign(K1 + 2 * K2, 0);
            Poly m;
            m[*M[i].second] = 1;
            Poly f = times(M[i].first->value, m), d = times(M[i].first->charge, m), z = substitute(f, S), q = substitute(d, C);
            plus(z, f, P - two);                 // invariance
            project(z, X[i].data(), K1, 1);
            project(raise(f), X[i].data(), K1, 2);
            plus(q, substitute(d, C2), 1);       // the charge
            plus(q, d, two);
            project(q, X[i].data() + K1, K2, 3);
            project(f, X[i].data() + K1 + K2, K2, 4);
        }
        std::vector<char> pivot;
        eliminate(X, K1, &pivot);
        std::vector<Row> D, F;
        for (size_t i = 0; i < n; i++) if (!pivot[i]) { D.push_back(Row(X[i].begin() + K1, X[i].begin() + K1 + K2)); F.push_back(Row(X[i].begin() + K1 + K2, X[i].end())); }
        dim[{r, b}] = (long)F.size();
        rank[{r, b}] = (long)eliminate(D, K2);
        if (F.size() > K2 - 40 || eliminate(F, K2) != F.size()) { printf("FAIL width\n"); return 1; }
        if (getenv("TIMES")) fprintf(stderr, "r %d b %d: %zu, %ld\n", r, b, n, dim[{r, b}]);
    }
    auto here = characters(W1, W2), above = characters(W1 - 1, W2 + 1);
    for (int b = 0; b <= W1; b++) {
        long signed_dim = 0;
        for (auto &x : dim) if (x.first.second == b) signed_dim += x.first.first & 1 ? -x.second : x.second;
        printf("count %d  %ld %ld\n", b, here[b] - (b < (int)above.size() ? above[b] : 0), signed_dim);
    }
    for (auto &x : dim) if (x.second) {
        auto k = std::make_pair(x.first.first - 1, x.first.second + 1);
        printf("%d %d  %ld %ld\n", x.first.first, x.first.second, x.second, x.second - rank[x.first] - (rank.count(k) ? rank[k] : 0));
    }
}
