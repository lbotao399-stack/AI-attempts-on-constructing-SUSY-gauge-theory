// Ranks modulo 2^31 - 19 for localization.md.  Letters are jets of one even and one odd variable.
//   localized free  r j1 j2 b0  ->  monomials, rank of D          (jets of u = 1/beta and gamma, total u-degree r - b0)
//   localized lists w1 w2 r b   ->  lists, dimension of their span, rank of D on it   (jets of beta and gamma)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
typedef uint64_t u64;
static const u64 P = 2147483629ULL;
static u64 binom[64][64];
static int base;                       // letter (m,n) is the byte m*base + n, or numbered by m+n if base = 0
static char id(int m, int n) { return (char)(base ? m * base + n : (m + n) * (m + n + 1) / 2 + n); }
static u64 neg(u64 a) { return a ? P - a : 0; }

struct Term { u64 c; std::string odd, even; };          // sorted odd letters, sorted even letters
typedef std::unordered_map<std::string, u64> Poly;

static int insert(std::string &g, char x) {              // g * x for odd letters; returns the sign or 0
    size_t k = g.size();
    int s = 1;
    while (k && g[k - 1] > x) k--, s = -s;
    if (k && g[k - 1] == x) return 0;
    g.insert(g.begin() + k, x);
    return s;
}

static std::string key(const std::string &odd, const std::string &even) {
    return std::string(1, (char)odd.size()) + odd + even;
}

static void add(Poly &p, u64 c, const std::string &odd, std::string even) {
    std::sort(even.begin(), even.end());
    u64 &x = p[key(odd, even)];
    x = (x + c) % P;
}

static size_t rank(std::vector<Poly> &polys) {
    std::unordered_map<std::string, int> index;
    std::vector<std::vector<std::pair<int, u64>>> rows;
    for (auto &p : polys) {
        std::vector<std::pair<int, u64>> v;
        for (auto &x : p)
            if (x.second) v.push_back({index.emplace(x.first, (int)index.size()).first->second, x.second});
        if (v.size()) rows.push_back(v);
        Poly().swap(p);
    }
    const size_t cols = index.size(), block = 256;
    std::sort(rows.begin(), rows.end(), [](auto &a, auto &b) { return a.size() < b.size(); });
    std::vector<std::vector<uint32_t>> pivot(cols);
    std::vector<int> order;
    auto reduce = [&](std::vector<u64> &d, size_t from, size_t to) {
        for (size_t q = from; q < to; q++) {
            const int c = order[q];
            if (!d[c]) continue;
            const u64 m = P - d[c];
            const uint32_t *v = pivot[c].data();
            for (size_t j = 0; j < cols; j++) d[j] = (d[j] + m * v[j]) % P;
        }
    };
    for (size_t s = 0; s < rows.size() && order.size() < cols; s += block) {
        const size_t e = std::min(rows.size(), s + block), known = order.size();
        std::vector<std::vector<u64>> dense(e - s);
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = s; i < e; i++) {
            dense[i - s].assign(cols, 0);
            for (auto &x : rows[i]) dense[i - s][x.first] = x.second;
            reduce(dense[i - s], 0, known);
        }
        for (auto &d : dense) {
            reduce(d, known, order.size());
            size_t c = 0;
            while (c < cols && !d[c]) c++;
            if (c == cols) continue;
            u64 inv = 1, a = d[c];
            for (u64 x = P - 2; x; x >>= 1, a = a * a % P)
                if (x & 1) inv = inv * a % P;
            pivot[c].resize(cols);
            for (size_t j = 0; j < cols; j++) pivot[c][j] = (uint32_t)(d[j] * inv % P);
            order.push_back((int)c);
        }
    }
    return order.size();
}

// ---- D on jets of u and gamma: D gamma = u g_1 g_2, D u = -u (u_1 g_2 - u_2 g_1) ----
static std::vector<Term> d_gamma(int m, int n) {
    std::vector<Term> out;
    for (int a = 0; a <= m; a++) for (int b = 0; b <= n; b++)
        for (int c = 0; c <= m - a; c++) for (int d = 0; d <= n - b; d++) {
            const u64 k = binom[m][a] * binom[n][b] % P * binom[m - a][c] % P * binom[n - b][d] % P;
            std::string g;
            const int s = insert(g, id(c + 1, d)) * insert(g, id(m - a - c, n - b - d + 1));
            if (s) out.push_back({s > 0 ? k : neg(k), g, a || b ? std::string(1, id(a, b)) : ""});
        }
    return out;
}

static std::vector<Term> d_u(int m, int n) {
    std::vector<Term> out;
    for (int a = 0; a <= m; a++) for (int b = 0; b <= n; b++)
        for (int c = 0; c <= m - a; c++) for (int d = 0; d <= n - b; d++) {
            const u64 k = binom[m][a] * binom[n][b] % P * binom[m - a][c] % P * binom[n - b][d] % P;
            const std::string u = a || b ? std::string(1, id(a, b)) : "";
            out.push_back({neg(k), std::string(1, id(m - a - c, n - b - d + 1)), u + id(c + 1, d)});
            out.push_back({k, std::string(1, id(m - a - c + 1, n - b - d)), u + id(c, d + 1)});
        }
    return out;
}

static int least(int r) {                 // fewest derivatives on r different ghosts
    int total = 0, k = 1;
    for (; r > k + 1; r -= k + 1, k++) total += k * (k + 1);
    return total + k * r;
}

static int run_free(int r, int j1, int j2, long long b0) {
    base = 0;
    const int top = j1 + j2 - (r ? least(r - 1) : 0);   // most derivatives on one letter
    if (top > 20) return 5;
    std::vector<std::pair<int, int>> letters;
    for (int m = 0; m <= j1; m++) for (int n = 0; n <= j2 && m + n <= top; n++) if (m || n) letters.push_back({m, n});
    std::vector<std::vector<Term>> dg(256), du(256);
    for (int m = 0; m <= j1; m++) for (int n = 0; n <= j2 && m + n <= top; n++) {
        du[(unsigned char)id(m, n)] = d_u(m, n);
        if (m || n) dg[(unsigned char)id(m, n)] = d_gamma(m, n);
    }
    std::vector<Term> basis;
    std::string g, u;
    auto even = [&](auto &&self, size_t i, int x, int y) -> void {
        if (!x && !y) { Term t{1, "", u}; int s = 1; for (char l : g) s *= insert(t.odd, l); basis.push_back(t); return; }
        for (size_t k = i; k < letters.size(); k++) {
            auto [m, n] = letters[k];
            if (m <= x && n <= y) { u.push_back(id(m, n)); self(self, k, x - m, y - n); u.pop_back(); }
        }
    };
    auto odd = [&](auto &&self, size_t i, int left, int x, int y) -> void {
        if (!left) { even(even, 0, x, y); return; }
        for (size_t k = i; k < letters.size(); k++) {
            auto [m, n] = letters[k];
            if (m <= x && n <= y) { g.push_back(id(m, n)); self(self, k + 1, left - 1, x - m, y - n); g.pop_back(); }
        }
    };
    odd(odd, 0, r, j1, j2);
    const u64 degree = (u64)((((long long)r - b0) % (long long)P + (long long)P) % (long long)P);
    std::vector<Poly> rows(basis.size());
    #pragma omp parallel for schedule(dynamic, 64)
    for (size_t i = 0; i < basis.size(); i++) {
        const Term &t = basis[i];
        auto put = [&](u64 c, const std::string &front, const std::string &back, const Term &d, const std::string &ev) {
            std::string o = front;                       // front * d.odd * back
            int s = 1;
            for (char x : d.odd) if (s) s *= insert(o, x);
            for (char x : back) if (s) s *= insert(o, x);
            if (s) add(rows[i], s > 0 ? c * d.c % P : neg(c * d.c % P), o, ev + d.even);
        };
        const u64 zero = (degree + P - t.even.size() % P) % P;                     // power of the undifferentiated u
        for (auto &d : du[0]) put(zero, "", t.odd, d, t.even);
        for (size_t k = 0; k < t.even.size(); k++) {
            std::string rest = t.even;
            rest.erase(k, 1);
            for (auto &d : du[(unsigned char)t.even[k]]) put(1, "", t.odd, d, rest);
        }
        for (size_t k = 0; k < t.odd.size(); k++)
            for (auto &d : dg[(unsigned char)t.odd[k]]) put(k & 1 ? P - 1 : 1, t.odd.substr(0, k), t.odd.substr(k + 1), d, t.even);
    }
    const size_t n = basis.size();
    printf("%zu %zu\n", n, rank(rows));
    return 0;
}

// ---- lists: products of jets of S = g_1 g_2, J_i = beta g_i, B = beta^2 ----
struct Jet { int t, m, n; };                              // t = 0 S, 1 J_1, 2 J_2, 3 B
static const int WT1[4] = {1, 2, 1, 2}, WT2[4] = {1, 1, 2, 2}, GH[4] = {2, 1, 1, 0}, NB[4] = {0, 1, 1, 2};

static std::vector<Term> jet(const Jet &f) {
    std::vector<Term> out;
    for (int a = 0; a <= f.m; a++) for (int b = 0; b <= f.n; b++) {
        const u64 k = binom[f.m][a] * binom[f.n][b] % P;
        const int c = f.m - a, d = f.n - b;
        if (f.t == 0) {
            std::string g;
            const int s = insert(g, id(a + 1, b)) * insert(g, id(c, d + 1));
            if (s) out.push_back({s > 0 ? k : neg(k), g, ""});
        } else if (f.t == 3) {
            out.push_back({k, "", std::string(1, id(a, b)) + id(c, d)});
        } else {
            out.push_back({k, std::string(1, f.t == 1 ? id(a + 1, b) : id(a, b + 1)), std::string(1, id(c, d))});
        }
    }
    return out;
}

static int run_lists(int w1, int w2, int r, int b) {
    base = w2 + 1;
    if (w1 * base + w2 > 255) return 5;
    std::vector<std::vector<std::vector<std::vector<Term>>>> table(4);
    for (int t = 0; t < 4; t++) {
        table[t].resize(w1 + 1);
        for (int m = 0; m + WT1[t] <= w1 + 1; m++) for (int n = 0; n + WT2[t] <= w2 + 1; n++) table[t][m].push_back(jet({t, m, n}));
    }
    auto evaluate = [&](const std::vector<Jet> &list, u64 c, Poly &out) {
        std::vector<Term> now = {{c, "", ""}};
        for (auto &f : list) {
            std::unordered_map<std::string, Term> next;
            for (auto &a : now) for (auto &t : table[f.t][f.m][f.n]) {
                Term p{a.c * t.c % P, a.odd, a.even + t.even};
                int s = 1;
                for (char x : t.odd) if (s) s *= insert(p.odd, x);
                if (!s) continue;
                if (s < 0) p.c = neg(p.c);
                std::sort(p.even.begin(), p.even.end());
                auto it = next.emplace(key(p.odd, p.even), p);
                if (!it.second) it.first->second.c = (it.first->second.c + p.c) % P;
            }
            now.clear();
            for (auto &x : next) if (x.second.c) now.push_back(x.second);
        }
        for (auto &t : now) add(out, t.c, t.odd, t.even);
    };
    std::vector<Jet> all, list;
    for (int t = 0; t < 4; t++) for (int m = 0; m <= w1 - WT1[t]; m++) for (int n = 0; n <= w2 - WT2[t]; n++) all.push_back({t, m, n});
    std::vector<std::vector<Jet>> lists;
    auto walk = [&](auto &&self, size_t i, int x, int y, int gh, int nb) -> void {
        if (!gh && !nb) { if (!x && !y) lists.push_back(list); return; }
        for (size_t k = i; k < all.size(); k++) {
            const Jet &f = all[k];
            const int a = x - WT1[f.t] - f.m, c = y - WT2[f.t] - f.n, g = gh - GH[f.t], h = nb - NB[f.t];
            if (a < 0 || c < 0 || g < 0 || h < 0) continue;
            list.push_back(f);
            self(self, f.t == 1 || f.t == 2 ? k + 1 : k, a, c, g, h);
            list.pop_back();
        }
    };
    walk(walk, 0, w1, w2, r, b);
    std::vector<Poly> value(lists.size()), image(lists.size());
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t i = 0; i < lists.size(); i++) {
        evaluate(lists[i], 1, value[i]);
        bool minus = false;
        for (size_t k = 0; k < lists[i].size(); k++) {     // D S = 0, D J_i = d_i S, D B = 2 (d_2 J_1 - d_1 J_2)
            const Jet f = lists[i][k];
            auto l = lists[i];
            if (f.t == 1 || f.t == 2) {
                l[k] = f.t == 1 ? Jet{0, f.m + 1, f.n} : Jet{0, f.m, f.n + 1};
                evaluate(l, minus ? P - 1 : 1, image[i]);
                minus = !minus;
            } else if (f.t == 3) {
                l[k] = {1, f.m, f.n + 1};
                evaluate(l, minus ? P - 2 : 2, image[i]);
                l[k] = {2, f.m + 1, f.n};
                evaluate(l, minus ? 2 : P - 2, image[i]);
            }
        }
    }
    const size_t a = rank(value), d = rank(image);
    printf("%zu %zu %zu\n", lists.size(), a, d);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    for (int i = 0; i < 64; i++) {
        binom[i][0] = 1;
        for (int j = 1; j <= i; j++) binom[i][j] = (binom[i - 1][j - 1] + (j < i ? binom[i - 1][j] : 0)) % P;
    }
    if (!strcmp(argv[1], "free")) return run_free(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoll(argv[5]));
    return run_lists(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]));
}
