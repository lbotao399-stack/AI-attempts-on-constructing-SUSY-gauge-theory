// Ranks of the tree charge on colour singlets that are highest weight vectors of the dotted rotations.
//   highest W1 W2 H [first r] [last r]     W1 >= W2, H = number of letters b, all r by default
// For every ghost number r it prints: dimension, rank of delta into r, the same with the variations E D F, the same with E F.
// Arithmetic modulo P = 2^31 - 19.  Letters l_t of the weight basis t = +,0,-, as in check_cohomology.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
typedef uint64_t u64; typedef int64_t i64;
static const i64 P = 2147483629;
static i64 md(i64 x) { x %= P; return x < 0 ? x+P : x; }
static i64 pw(i64 a, i64 e) { i64 r = 1; for (a = md(a); e; e >>= 1, a = a*a%P) if (e&1) r = r*a%P; return r; }
static i64 bin(int n, int k) { i64 r = 1; for (int i = 0; i < k; i++) r = r*(n-i)/(i+1); return r; }
// letter = parity*2^12 + a1*2^7 + a2*2^2 + t; even letters come first
typedef basic_string<char16_t> Word;
static int L(int p, int t, int a, int b) { return p<<12 | a<<7 | b<<2 | t; }
static int par(int x) { return x>>12; }
static int A1(int x) { return x>>7 & 31; }
static int A2(int x) { return x>>2 & 31; }
static int T(int x) { return x & 3; }
struct Hash { size_t operator()(const Word& w) const { u64 h = 1469598103934665603ull; for (char16_t c : w) h = (h ^ c)*1099511628211ull; return h ^ h>>29; } };
typedef unordered_map<Word, i64, Hash> Poly;
static int canon(Word& w) {                       // sorts, returns the sign of the odd letters or 0
    int s = 1;
    for (size_t i = 1; i < w.size(); i++)
        for (size_t j = i; j && w[j-1] >= w[j]; j--) {
            bool odd = par(w[j-1]) && par(w[j]);
            if (w[j-1] == w[j]) { if (odd) return 0; break; }
            if (odd) s = -s;
            swap(w[j-1], w[j]);
        }
    return s;
}
static void put(Poly& p, Word w, i64 c) { int s = canon(w); if (s && c) { i64& v = p[w]; v = md(v+s*c); } }
static Poly mul(const Poly& a, const Poly& b) {
    Poly r;
    for (auto& x : a) for (auto& y : b) if (x.second && y.second) put(r, x.first+y.first, x.second*y.second%P);
    return r;
}
// l_t([C,X]) = sum of coefficient l_s(C) l_u(X)
struct Br { int s, u, c; };
static vector<Br> bracket[3];
static void colour() {
    // [t_0,t_+-] = +-t_+-, [t_+,t_-] = t_0, kappa(t_i,t_dual) = 1, dual = 2,1,0; indices 0,1,2 = +,0,-
    int c[3][3][3] = {};                           // [t_i,t_j] = sum c[i][j][k] t_k
    c[1][0][0] = 1; c[0][1][0] = -1; c[1][2][2] = -1; c[2][1][2] = 1; c[0][2][1] = 1; c[2][0][1] = -1;
    // C = sum C^i t_i, C^i = l_{2-i}(C); l_t(t_k) = 1 if k = 2-t
    for (int t = 0; t < 3; t++) for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++)
        if (c[i][j][2-t]) bracket[t].push_back({2-i, 2-j, c[i][j][2-t]});
}
static void delta(const Word& w, i64 f, Poly& out) {   // odd derivation; letters b come first, so signs only from ghosts
    int sign = 1; i64 half = pw(2, P-2);
    for (size_t k = 0; k < w.size(); k++) {
        int x = w[k], p = par(x), a = A1(x), b = A2(x);
        for (int i = 0; i <= a; i++) for (int j = 0; j <= b; j++) {
            if (!i && !j) continue;
            if (p && i == a && j == b) continue;
            i64 q = bin(a, i)*bin(b, j)%P*f%P*(p ? half : 1)%P;
            for (auto& z : bracket[T(x)]) {
                Word v = w.substr(0, k); v += char16_t(L(1, z.s, i, j)); v += char16_t(L(p, z.u, a-i, b-j)); v += w.substr(k+1);
                put(out, v, md(sign*z.c*q));
            }
        }
        if (p) sign = -sign;
    }
}
static void raise(const Word& w, bool dotted, Poly& out) {
    for (size_t k = 0; k < w.size(); k++) {
        int x = w[k], t = T(x); Word v = w; i64 c;
        if (dotted) { if (!A2(x)) continue; c = A2(x); v[k] = L(par(x), t, A1(x)+1, A2(x)-1); }
        else { if (t == 0) continue; c = t == 1 ? 1 : -1; v[k] = L(par(x), t-1, A1(x), A2(x)); }
        put(out, v, c);
    }
}
static void words(int W1, int W2, int m, int r, int h, vector<Word>& out) {
    vector<int> ls;
    for (int p = 0; p < 2; p++) for (int a = 0; a <= W1; a++) for (int b = 0; b <= W2; b++) for (int t = 0; t < 3; t++)
        if (p ? a+b > 0 : a < W1 && b < W2) ls.push_back(L(p, t, a, b));
    sort(ls.begin(), ls.end());
    size_t nb = 0; while (nb < ls.size() && !par(ls[nb])) nb++;
    Word w;
    auto grow = [&](auto&& self, size_t i, int r1, int r2, int c, int m, int b) -> void {
        if (!c && !b) { if (!r1 && !r2 && !m) out.push_back(w); return; }
        if (r1 < b || r2 < b || abs(m) > c+b || r1+r2 < 2*b+c) return;
        if (!b && i < nb) i = nb;
        size_t end = b ? nb : ls.size();
        for (; i < end; i++) {
            int x = ls[i], q = par(x), d1 = A1(x)+1-q, d2 = A2(x)+1-q;
            if (d1 > r1 || d2 > r2) continue;
            w.push_back(x); self(self, i+q, r1-d1, r2-d2, c-q, m-(1-T(x)), b-1+q); w.pop_back();
        }
    };
    grow(grow, 0, W1, W2, r, m, h);
}
typedef vector<uint32_t> Row;
// reduced row echelon form; returns pivot columns
static vector<int> rref(vector<Row>& m, int cols, bool full) {
    vector<int> piv; size_t top = 0;
    for (int c = 0; c < cols && top < m.size(); c++) {
        size_t i = top; while (i < m.size() && !m[i][c]) i++;
        if (i == m.size()) continue;
        swap(m[i], m[top]);
        i64 inv = pw(m[top][c], P-2);
        for (int j = c; j < cols; j++) m[top][j] = m[top][j]*inv%P;
        const uint32_t* s = m[top].data();
        for (size_t k = full ? 0 : top+1; k < m.size(); k++) if (k != top && m[k][c]) {
            u64 f = P-m[k][c]; uint32_t* d = m[k].data();
            for (int j = c; j < cols; j++) d[j] = (d[j]+f*s[j])%P;
        }
        piv.push_back(c); top++;
    }
    return piv;
}
struct Singlet { vector<pair<int, uint32_t>> v; int free; };   // combination of words, 1 on the free word
struct Singlets { vector<Word> ws; vector<Singlet> s; unordered_map<Word, int, Hash> free; };
struct Sector {                                   // highest weight vectors as combinations of colour singlets, identity on the free words
    Singlets base; unordered_map<Word, int, Hash> free; int dim = 0;
    struct Block { vector<int> s; vector<Row> v; }; vector<Block> blocks; size_t big = 0;
};
static vector<Row> kernel(const vector<map<int, i64>>& eq, int n, vector<int>& fr) {
    // eliminate sparsely in the order of the columns, then read off the kernel
    vector<Row> m; for (auto& e : eq) { Row r(n, 0); bool z = true; for (auto& x : e) if (x.second) { r[x.first] = x.second; z = false; } if (!z) m.push_back(r); }
    vector<int> piv = rref(m, n, true); vector<char> isp(n, 0); for (int c : piv) isp[c] = 1;
    for (int c = 0; c < n; c++) if (!isp[c]) fr.push_back(c);
    vector<Row> v;
    for (int f : fr) { Row r(n, 0); r[f] = 1; for (size_t i = 0; i < piv.size(); i++) r[piv[i]] = m[i][f] ? P-m[i][f] : 0; v.push_back(r); }
    return v;
}
static Singlets singlets(int W1, int W2, int r, int h) {
    Singlets o; if (W2 < 0) return o;
    words(W1, W2, 0, r, h, o.ws);
    map<Word, vector<int>> type;
    for (size_t i = 0; i < o.ws.size(); i++) { Word t = o.ws[i]; for (auto& x : t) x >>= 2; type[t].push_back(i); }
    vector<vector<int>> todo; for (auto& t : type) todo.push_back(t.second);
    vector<vector<Singlet>> got(todo.size());
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t b = 0; b < todo.size(); b++) {
        unordered_map<Word, int, Hash> row; vector<map<int, i64>> eq; auto& ix = todo[b];
        for (size_t c = 0; c < ix.size(); c++) { Poly p; raise(o.ws[ix[c]], false, p);
            for (auto& x : p) if (x.second) { auto it = row.emplace(x.first, eq.size()); if (it.second) eq.emplace_back(); eq[it.first->second][c] = x.second; } }
        vector<int> fr; vector<Row> v = kernel(eq, ix.size(), fr);
        for (size_t i = 0; i < v.size(); i++) { Singlet s; s.free = ix[fr[i]]; for (size_t c = 0; c < ix.size(); c++) if (v[i][c]) s.v.push_back({ix[c], v[i][c]}); got[b].push_back(s); }
    }
    for (auto& g : got) for (auto& s : g) { o.free[o.ws[s.free]] = o.s.size(); o.s.push_back(s); }
    return o;
}
static Sector sector(int W1, int W2, int r, int h) {
    Sector s; s.base = singlets(W1, W2, r, h); Singlets up = singlets(W1+1, W2-1, r, h); auto& B = s.base;
    map<vector<int>, vector<int>> type;
    for (size_t i = 0; i < B.s.size(); i++) { vector<int> t; for (int x : B.ws[B.s[i].free]) t.push_back(par(x)*100+A1(x)+A2(x)); sort(t.begin(), t.end()); type[t].push_back(i); }
    vector<vector<int>> todo; for (auto& t : type) todo.push_back(t.second);
    sort(todo.begin(), todo.end(), [](auto& a, auto& b) { return a.size() > b.size(); });
    s.blocks.resize(todo.size()); vector<vector<int>> fr(todo.size()); if (todo.size()) s.big = todo[0].size();
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t b = 0; b < todo.size(); b++) {
        unordered_map<int, int> row; vector<map<int, i64>> eq; auto& ix = todo[b];
        for (size_t c = 0; c < ix.size(); c++) for (auto& y : B.s[ix[c]].v) {
            Poly p; raise(B.ws[y.first], true, p);
            for (auto& x : p) { auto f = up.free.find(x.first); if (f == up.free.end()) continue;
                auto it = row.emplace(f->second, eq.size()); if (it.second) eq.emplace_back(); auto& e = eq[it.first->second][c]; e = (e+x.second*y.second)%P; } }
        s.blocks[b].s = ix; s.blocks[b].v = kernel(eq, ix.size(), fr[b]);
    }
    for (size_t b = 0; b < todo.size(); b++) for (int f : fr[b]) s.free[B.ws[B.s[todo[b][f]].free]] = s.dim++;
    return s;
}
// lists: generators S, J1, J2, B with derivatives
struct Gen { int n, a, b; bool operator<(const Gen& o) const { return array<int,3>{n,a,b} < array<int,3>{o.n,o.a,o.b}; } bool operator==(const Gen& o) const { return n==o.n && a==o.a && b==o.b; } };
typedef vector<Gen> List;
static const int D1[4] = {1,2,1,2}, D2[4] = {1,1,2,2}, GH[4] = {2,1,1,0};
static int order(List& F) {
    int s = 1;
    for (size_t i = 1; i < F.size(); i++) for (size_t j = i; j && !(F[j-1] < F[j]); j--) {
        bool odd = GH[F[j-1].n]&1 && GH[F[j].n]&1;
        if (F[j-1] == F[j]) { if (odd) return 0; break; }
        if (odd) s = -s;
        swap(F[j-1], F[j]);
    }
    return s;
}
static map<Gen, Poly> jets;
static const Poly& jet(const Gen& g) {
    auto it = jets.find(g); if (it != jets.end()) return it->second;
    Poly p;
    auto x = [&](int which, int t) { return which == 0 ? L(0, t, 0, 0) : which == 1 ? L(1, t, 1, 0) : L(1, t, 0, 1); };
    if (!g.a && !g.b) { int u = g.n == 0 ? 1 : g.n == 1 ? 1 : g.n == 2 ? 2 : 0, v = g.n == 0 ? 2 : 0;
        for (int t = 0; t < 3; t++) { Word w; w += char16_t(x(u, t)); w += char16_t(x(v, 2-t)); put(p, w, 1); } }
    else { Gen q = g; bool one = g.a > 0; one ? q.a-- : q.b--; Poly base = jet(q);
        for (auto& y : base) for (size_t k = 0; k < y.first.size(); k++) { Word w = y.first; int l = w[k]; w[k] = L(par(l), T(l), A1(l)+one, A2(l)+!one); put(p, w, y.second); } }
    return jets[g] = p;
}
static void alljets(int W1, int W2) { for (int n = 0; n < 4; n++) for (int a = 0; a <= W1; a++) for (int b = 0; b <= W2; b++) if (D1[n]+a <= W1+1 && D2[n]+b <= W2+1) jet({n, a, b}); }
static void lists(int W1, int W2, int r, int h, vector<List>& out) {
    vector<Gen> gs; for (int n = 0; n < 4; n++) for (int a = 0; D1[n]+a <= W1; a++) for (int b = 0; D2[n]+b <= W2; b++) gs.push_back({n, a, b});
    sort(gs.begin(), gs.end()); List F;
    auto grow = [&](auto&& self, size_t i, int r1, int r2, int r, int h) -> void {
        if (r < 0 || h < 0) return;
        if (!r1 && !r2) { if (!r && !h) out.push_back(F); return; }
        for (; i < gs.size(); i++) { auto& g = gs[i]; int d1 = D1[g.n]+g.a, d2 = D2[g.n]+g.b; if (d1 > r1 || d2 > r2) continue;
            F.push_back(g); self(self, i+(GH[g.n]&1), r1-d1, r2-d2, r-GH[g.n], h-(2-GH[g.n])); F.pop_back(); }
    };
    if (r >= 0 && h >= 0) grow(grow, 0, W1, W2, r, h);
}
static void product(const List& F, i64 sign, Poly& out) {
    Poly p; p[Word()] = md(sign);
    for (auto& g : F) p = mul(p, jets.at(g));
    for (auto& x : p) { i64& v = out[x.first]; v = md(v+x.second); }
}
static Poly evaluate(const List& F, bool vary) {
    Poly out; if (!vary) { product(F, 1, out); return out; }
    int s = 1;
    for (size_t i = 0; i < F.size(); i++) { Gen g = F[i]; List G = F;
        if (g.n == 1) { G[i] = {0, g.a+1, g.b}; product(G, s, out); }
        if (g.n == 2) { G[i] = {0, g.a, g.b+1}; product(G, s, out); }
        if (g.n == 3) { G[i] = {1, g.a, g.b+1}; product(G, 2*s, out); G[i] = {2, g.a+1, g.b}; product(G, -2*s, out); }
        if (GH[g.n]&1) s = -s; }
    return out;
}
static vector<Row> listrows(int W1, int W2, int r, int h, bool vary, const Sector& target) {
    vector<List> all; lists(W1, W2, r, h, all); vector<Row> rows; if (all.empty() || !target.dim) return rows;
    map<vector<int>, vector<int>> type;
    for (size_t i = 0; i < all.size(); i++) { vector<int> t; for (auto& g : all[i]) t.push_back((g.n == 0 ? 0 : g.n == 3 ? 2 : 1)*100+g.a+g.b); sort(t.begin(), t.end()); type[t].push_back(i); }
    vector<vector<int>> todo; for (auto& t : type) todo.push_back(t.second);
    vector<Row> val(all.size());
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t i = 0; i < all.size(); i++) { Row v(target.dim, 0); for (auto& x : evaluate(all[i], vary)) { auto it = target.free.find(x.first); if (it != target.free.end()) v[it->second] = x.second; } val[i] = v; }
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t b = 0; b < todo.size(); b++) {
        auto& ix = todo[b]; map<List, int> row; vector<map<int, i64>> eq;
        for (size_t c = 0; c < ix.size(); c++) { const List& F = all[ix[c]];
            for (size_t k = 0; k < F.size(); k++) {
                auto add = [&](Gen g, i64 q) { List G = F; G[k] = g; int s = order(G); if (!s) return; auto it = row.emplace(G, eq.size()); if (it.second) eq.emplace_back(); auto& e = eq[it.first->second][c]; e = md(e+s*q); };
                Gen g = F[k]; if (g.b) add({g.n, g.a+1, g.b-1}, g.b); if (g.n == 2) add({1, g.a, g.b}, 1); } }
        vector<int> fr; vector<Row> ker = kernel(eq, ix.size(), fr); vector<Row> mine;
        for (auto& k : ker) { vector<u64> s(target.dim, 0); for (size_t c = 0; c < ix.size(); c++) if (k[c]) for (int j = 0; j < target.dim; j++) s[j] = (s[j]+(u64)k[c]*val[ix[c]][j])%P; mine.emplace_back(s.begin(), s.end()); }
        #pragma omp critical
        rows.insert(rows.end(), mine.begin(), mine.end());
    }
    return rows;
}
static int rk(vector<Row>& m, int cols) { int k = rref(m, cols, false).size(); m.resize(k); return k; }
int main(int argc, char** argv) {
    int W1 = atoi(argv[1]), W2 = atoi(argv[2]), H = atoi(argv[3]), lo = argc > 4 ? atoi(argv[4]) : 0, hi = argc > 5 ? atoi(argv[5]) : 99;
    colour(); alljets(W1, W2); Sector old; bool have = false;
    for (int r = max(lo-1, 0); r <= hi && r+2*H <= W1+W2; r++) {
        Sector s = sector(W1, W2, r, H); vector<Row> m;
        if (r >= lo) {
            if (have && old.dim && s.dim) {
                auto& B = old.base; vector<vector<pair<int, i64>>> im(B.ws.size());
                #pragma omp parallel for schedule(dynamic, 64)
                for (size_t c = 0; c < B.ws.size(); c++) { Poly p; delta(B.ws[c], 1, p); for (auto& x : p) if (x.second) { auto it = s.free.find(x.first); if (it != s.free.end()) im[c].push_back({it->second, x.second}); } }
                for (auto& b : old.blocks) {
                    vector<Row> one(b.s.size());
                    #pragma omp parallel for schedule(dynamic, 16)
                    for (size_t c = 0; c < b.s.size(); c++) { Row v(s.dim, 0); for (auto& y : B.s[b.s[c]].v) for (auto& x : im[y.first]) v[x.first] = (v[x.first]+(u64)y.second*x.second)%P; one[c] = v; }
                    size_t n0 = m.size(); m.resize(n0+b.v.size());
                    #pragma omp parallel for schedule(dynamic, 4)
                    for (size_t i = 0; i < b.v.size(); i++) { Row v(s.dim, 0); for (size_t c = 0; c < b.s.size(); c++) if (b.v[i][c]) for (int j = 0; j < s.dim; j++) v[j] = (v[j]+(u64)b.v[i][c]*one[c][j])%P; m[n0+i] = v; }
                }
            }
            int in = rk(m, s.dim); vector<Row> e = m;
            for (auto& x : listrows(W1, W2, r-1, H+1, true, s)) m.push_back(x);
            int va = rk(m, s.dim);
            for (auto& x : listrows(W1, W2, r, H, false, s)) e.push_back(x);
            int pr = rk(e, s.dim);
            printf("%d %d %d %d : %d %d %d %d   words %zu block %zu\n", W1, W2, r, H, s.dim, in, va, pr, s.base.ws.size(), s.big); fflush(stdout);
        }
        old = move(s); have = true;
    }
}
