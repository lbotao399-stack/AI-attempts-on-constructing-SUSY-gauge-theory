// A representative of the class of Proposition O (b) of classical.md, for Sp(4) at tree level.
//
//   secondary [seed]
//
// With S = e^{ij} tr c_i c_j and J_i = tr b c_i, where c_i is the i-th derivative of the ghost, it solves dX = S^3 and dW_i = J_i S^2, forms
//   Y = 3 e^{ij} (d_i S) W_j - e^{ij} J_i (d_j X),
// and tests whether Y is closed and whether it is exact. Same representation as symplectic.cpp, modulo 2^31-1.
#pragma GCC diagnostic ignored "-Wreturn-type"               // the renamed main has no return
#define main program_main
#include "symplectic.cpp"
#undef main
typedef std::vector<Term> Poly;
static Poly times(const Poly &a, const Poly &b) {
    Poly o;
    for (auto &x : a) for (auto &y : b) { Traces t = x.t; t.insert(t.end(), y.t.begin(), y.t.end()); o.push_back({(long)red((u64)x.c * (u64)y.c), t}); }
    collect(o); return o;
}
static Poly scale(Poly a, long c) { u64 f = c >= 0 ? c % P : P - (-c) % P; for (auto &x : a) x.c = (long)red((u64)x.c * f); return a; }
static Poly plus(Poly a, const Poly &b) { a.insert(a.end(), b.begin(), b.end()); collect(a); return a; }
static Poly der(const Poly &a, int i) {
    Poly o;
    for (auto &x : a) for (size_t w = 0; w < x.t.size(); w++) for (size_t j = 0; j < x.t[w].size(); j++) {
        Term y = x; Letter &l = y.t[w][j]; int f = i ? ++l.n : ++l.m; y.c = (long)red((u64)x.c * f); o.push_back(y);
    }
    collect(o); return o;
}
static Poly charge(const Poly &a) {
    Poly o;
    for (auto &x : a) { Poly q; tree(x.t, q); for (auto &y : q) { u64 c = y.c > 0 ? y.c : P + y.c; o.push_back({(long)red((u64)x.c * c), y.t}); } }
    collect(o); return o;
}
// projection of a polynomial
static Row vec(const Poly &a, size_t K, u64 salt) { Row x(K, 0); for (auto &t : a) project(t, x.data(), K, salt); return x; }
static bool zero(const Row &x) { for (u32 y : x) if (y) return false; return true; }
// products of traces that are a basis of the singlets with the given weight
static std::vector<Traces> basis(int w1, int w2, int r, int b) {
    std::vector<Traces> all; u64 g = 88172645463325252ULL;
    auto rnd = [&]() { g ^= g << 13; g ^= g >> 7; g ^= g << 17; return g; };
    for (auto &c : contents(w1, w2, r, b)) {
        size_t D = singlets(c), K = 2 * D + 24, n = c.size(); std::vector<Row> R; std::vector<size_t> pc;
        for (long tries = 0; R.size() < D;) {
            if (++tries > 400000) fail("span");
            Word L = c; for (size_t i = n - 1; i; i--) std::swap(L[i], L[rnd() % (i + 1)]);
            Traces t; bool good = true;
            for (size_t i = 0; i < n;) {
                size_t left = n - i;
                if (left < 2) { good = false; break; }
                size_t k = 2 + rnd() % (left - 1);
                if (left - k == 1) continue;
                t.push_back(Word(L.begin() + i, L.begin() + i + k));
                i += k;
            }
            if (!good) continue;
            Row x(K, 0); project({1, t}, x.data(), K, 11);
            for (size_t k = 0; k < R.size(); k++) if (u64 f = x[pc[k]]) for (size_t j = 0; j < K; j++) x[j] = (u32)red(x[j] + (P - f) * R[k][j]);
            size_t p = 0; while (p < K && !x[p]) p++;
            if (p == K) continue;
            u64 iv = inverse(x[p]); for (auto &y : x) y = (u32)red(y * iv);
            R.push_back(x); pc.push_back(p); all.push_back(t);
        }
    }
    return all;
}
// a solution of D x = y in the weight (w1,w2) with r ghosts and b letters b; empty if there is none
static bool solve(const Poly &y, int w1, int w2, int r, int b, Poly &out, size_t *rk = nullptr) {
    auto B = basis(w1, w2, r, b); size_t n = B.size(), K = n + 60;
    std::vector<Row> M(n + 1);
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i <= n; i++) { M[i] = i < n ? vec(charge({{1, B[i]}}), K, 33) : vec(y, K, 33); M[i].resize(K + n + 1, 0); M[i][K + i] = 1; }
    std::vector<size_t> pc, pr;
    for (size_t i = 0; i <= n; i++) {
        for (size_t k = 0; k < pr.size(); k++) if (u64 f = M[i][pc[k]]) for (size_t j = 0; j < M[i].size(); j++) M[i][j] = (u32)red(M[i][j] + (P - f) * M[pr[k]][j]);
        size_t p = 0; while (p < K && !M[i][p]) p++;
        if (p == K && i < n) continue;
        if (p == K) {
            out.clear();
            for (size_t j = 0; j < n; j++) if (M[i][K + j]) out.push_back({(long)(P - M[i][K + j]), B[j]});
            if (rk) *rk = pr.size();
            return true;
        }
        u64 iv = inverse(M[i][p]); for (auto &z : M[i]) z = (u32)red(z * iv);
        pr.push_back(i); pc.push_back(p);
    }
    if (rk) *rk = pr.size() - 1;
    return false;
}
int main(int argc, char **argv) {
    N = 4; W1 = W2 = 5; RK = 2; DIM = 10;
    if (argc > 1) seed = atol(argv[1]);
    fact[0] = ifact[0] = 1;
    for (int i = 1; i < 64; i++) { fact[i] = red(fact[i - 1] * i); ifact[i] = inverse(fact[i]); }
    ghosts = (W1 + 2) * (W2 + 2) * N * N;
    value.resize(2 * ghosts);
    for (size_t i = 0; i < value.size(); i++) value[i] = mix(seed * 1000003 + i);
    size = G * G;
    for (int s : {1, -1}) for (Weight w : {Weight{1, 0}, Weight{1, 1}, Weight{2, 1}, Weight{0, 1}}) { for (int &x : w) x *= s; adjoint.push_back(w); }
    const size_t roots = adjoint.size();
    for (int i = 0; i < 2; i++) adjoint.push_back(Weight(2, 0));
    exterior = powers(true, DIM);
    symmetric = powers(false, 10);
    density = unit();
    for (size_t q = 0; q < roots; q++) { auto s = shift(density, adjoint[q]); for (size_t i = 0; i < size; i++) density[i] -= s[i]; }

    const Letter c1{0, 1, 0}, c2{0, 0, 1}, b{1, 0, 0};
    const Poly S = {{2, {{c1, c2}}}}, J[2] = {{{1, {{b, c1}}}}, {{1, {{b, c2}}}}}, S2 = times(S, S);
    Poly X, W[2], Z;
    printf("S^2 exact: %d\n", (int)solve(S2, 2, 2, 3, 0, Z));
    printf("S^3 exact: %d\n", (int)solve(times(S2, S), 3, 3, 5, 0, X));
    for (int i = 0; i < 2; i++) printf("J_%d S^2 exact: %d\n", i + 1, (int)solve(times(J[i], S2), i ? 3 : 4, i ? 4 : 3, 4, 1, W[i]));
    const Poly first = plus(times(der(S, 0), W[1]), scale(times(der(S, 1), W[0]), -1));
    const Poly second = plus(times(J[0], der(X, 1)), scale(times(J[1], der(X, 0)), -1));
    const Poly Y = plus(scale(first, 3), scale(second, -1));
    size_t rank;
    const bool exact = solve(Y, 5, 5, 5, 1, Z, &rank);
    printf("Y closed: %d\nY exact: %d\nrank of d at p^5 q^5 on five ghosts and one b: %zu\n", (int)zero(vec(charge(Y), 600, 6)), (int)exact, rank);
}
