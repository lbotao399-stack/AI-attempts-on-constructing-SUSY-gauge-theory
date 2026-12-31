// The charge through two loops for sp(N) in full colour, and its two-loop differential on rotation scalars or highest weights.
//
//   two_loop N w1 w2                                               test: d_0 d_n + ... + d_n d_0 = 0 for n = 0, 1, 2 on six words
//   two_loop N w1 w2 r b [seed] [scale]                            ranks for the differential from (r,b) to (r+1,b-2)
//
// d_n is formula (1) of action.md on products of traces, as in traces.py, with symplectic matrices as in symplectic.cpp. The normalization
// sum_a t_a x t_a = -(tr x + x^tau) differs from the one of action.md by a factor for each loop. The weights are the ones of fans.md §2.
//
// The second form prints three ranks of d_0 + d_1 + d_2 in the space of (r+1,b), (r+1,b-1), (r+1,b-2): on (r,b-2), then with (r,b-1), then with
// (r,b). A combination of the last elements that is closed after corrections does not raise the rank. If the page after one loop is known, the
// last difference is the rank of the two-loop differential plus that of d_0 + d_1 on the classes of (r,b). A scale other than 1 multiplies d_2.
// This violates d^2 = 0 and is a control.
#define main program_main
#include "symplectic.cpp"
#undef main
typedef std::vector<Term> Poly;
static u64 two_scale = 1;

static u64 weight(int n, const int *a, const int *b) {                   // derivatives of the n+1 letters that go to the first and second output
    if (n == 0) return 1;
    if (n == 1) return moment(a[0], a[1], b[0], b[1]);
    auto beta = [](int x, int y) { return red(red(fact[x] * fact[y]) * ifact[x + y + 1]); };
    u64 s = 0;
    for (int k = 0; k <= a[0]; k++) {
        u64 t = red(red(fact[a[0]] * ifact[k]) * ifact[a[0] - k]);
        t = red(t * red(beta(1 + a[1] + a[2] + k, a[0] - k) * beta(1 + a[1] + b[1], b[0] + k)));
        s = red(s + t * moment(a[1] + k, a[2], 1 + b[0] + b[1], b[2]));
    }
    return s;
}
static u64 residue(long c) { return c >= 0 ? (u64)c % P : P - (u64)(-c) % P; }

// the letters path[0..n-1] become t_0, ..., t_{n-1}, and path[n] becomes [y, [..[x, t_0].., t_{n-1}]], where x, y are the two outputs
static void path(int n, const Traces &t, const std::vector<std::pair<size_t, size_t>> &place, const Word &F, const std::vector<int> &at, Poly &o) {
    int ghost = -1;
    for (int p : at) if (!F[p].k) { if (ghost >= 0) return; ghost = p; }
    const int last = at[n];
    int sign = -1, before = 0;                                           // the active ghost moves to the front, the outputs to the last place
    for (int q = 0; q < ghost; q++) if (!F[q].k) sign = -sign;
    for (int q = 0; q < last; q++) if (!F[q].k && std::find(at.begin(), at.end(), q) == at.end()) before++;
    std::vector<std::pair<int, std::vector<int>>> words = {{1, {-1}}};   // -1: x, -2: y, otherwise the label of t
    for (int a = 0; a <= n; a++) {
        std::vector<std::pair<int, std::vector<int>>> next;
        for (auto &u : words) {
            auto l = u.second, r = u.second;
            l.insert(l.begin(), a < n ? a : -2);
            r.push_back(a < n ? a : -2);
            next.push_back({a < n ? -u.first : u.first, l});
            next.push_back({a < n ? u.first : -u.first, r});
        }
        words = next;
    }
    int m1[3], n1[3];
    auto rec = [&](auto &&self, int i) -> void {
        if (i <= n) {
            for (m1[i] = 0; m1[i] <= F[at[i]].m; m1[i]++) for (n1[i] = 0; n1[i] <= F[at[i]].n; n1[i]++) self(self, i + 1);
            return;
        }
        int a[3], b[3], am = 0, an = 0, bm = 0, bn = 0;
        u64 w = 1;
        for (int j = 0; j <= n; j++) {
            const int m2 = F[at[j]].m - m1[j], n2 = F[at[j]].n - n1[j];
            for (int y : {m1[j], n1[j], m2, n2}) w = red(w * ifact[y]);
            a[j] = m1[j] + n1[j]; b[j] = m2 + n2;
            am += m1[j]; an += n1[j]; bm += m2; bn += n2;
        }
        w = red(w * weight(n, a, b));
        if (n == 2) w = red(w * two_scale);
        if (ghost >= 0) w = red(w * inverse(2));
        for (int m = 0; m <= n; m++) {
            const Letter x{0, am + n - m, an + m}, y{ghost >= 0 ? 0 : 1, bm + m, bn + n - m};
            if (!(x.m + x.n) || (!y.k && !(y.m + y.n))) continue;
            u64 v = red(red(w * red(fact[x.m] * fact[x.n])) * red(fact[y.m] * fact[y.n]));
            v = red(v * red(fact[n] * red(ifact[m] * ifact[n - m])));
            for (auto &u : words) {
                Word middle;
                int px = 0, py = 0;
                for (int e : u.second) {
                    if (e == -1) px = (int)middle.size();
                    if (e == -2) py = (int)middle.size();
                    middle.push_back(e == -1 ? x : e == -2 ? y : Letter{2, e, 0});
                }
                int s = sign * u.first * (m & 1 ? -1 : 1);
                if (!y.k && py < px) s = -s;
                if (y.k && before & 1) s = -s;
                Traces q = t;
                for (int e = 0; e < n; e++) q[place[at[e]].first][place[at[e]].second] = {2, e, 0};
                Word &z = q[place[last].first];
                z.erase(z.begin() + place[last].second);
                z.insert(z.begin() + place[last].second, middle.begin(), middle.end());
                Poly now = {{s, q}};
                for (int e = 0; e < n; e++) {
                    Poly next;
                    for (auto &c : now) for (bool second : {false, true}) {
                        Traces out;
                        if (int f = contract(c.t, out, second, e)) next.push_back({c.c * f, out});
                    }
                    now = next;
                }
                for (auto &c : now) o.push_back({(long)red(v * residue(c.c)), c.t});
            }
        }
    };
    rec(rec, 0);
}
template <int n> static void fan(const Traces &t, Poly &o) {
    std::vector<std::pair<size_t, size_t>> place;
    Word F;
    for (size_t i = 0; i < t.size(); i++) for (size_t j = 0; j < t[i].size(); j++) { place.push_back({i, j}); F.push_back(t[i][j]); }
    std::vector<int> at(n + 1);
    auto choose = [&](auto &&self, int i, int from) -> void {
        if (i > n) {
            std::vector<int> p = at;
            do path(n, t, place, F, p, o); while (std::next_permutation(p.begin(), p.end()));
            return;
        }
        for (int q = from; q < (int)F.size(); q++) { at[i] = q; self(self, i + 1, q + 1); }
    };
    choose(choose, 0, 0);
}

static int test() {
    const Letter b{1, 0, 0}, b1{1, 1, 0}, b2{1, 0, 1}, c1{0, 1, 0}, c2{0, 0, 1}, c12{0, 1, 1};
    bool good = true;
    int seen = 0;
    for (auto &w : std::vector<Traces>{{{b, c1, b}, {b, c2}}, {{b, b, b2, c1}}, {{b, c1, b, c12, b}}, {{b, b1}, {b, b2}}, {{c1, b}, {c2, b}, {b, b}}, {{b, c1, c2, b, b1}}}) {
        Poly d[3];
        for (int n = 0; n < 3; n++) { charge[n](w, d[n]); collect(d[n]); }
        for (int n = 0; n < 3; n++) {
            Poly sum;
            bool live = false;
            for (int k = 0; k <= n; k++) {
                Poly part;
                for (auto &x : d[n - k]) { Poly q; charge[k](x.t, q); for (auto &y : q) part.push_back({(long)red((u64)x.c * residue(y.c)), y.t}); }
                collect(part);
                Row v(300, 0);
                for (auto &x : part) project(x, v.data(), v.size(), 55);
                live |= std::any_of(v.begin(), v.end(), [](u32 y) { return y != 0; });
                sum.insert(sum.end(), part.begin(), part.end());
            }
            collect(sum);
            Row v(300, 0);
            for (auto &x : sum) project(x, v.data(), v.size(), 55);
            good &= std::all_of(v.begin(), v.end(), [](u32 y) { return y == 0; });
            seen += live && n;
        }
    }
    printf("d^2 = 0 through two loops: %d, places where single terms are not zero: %d of 12\n", (int)good, seen);
    return !good;
}
int original_two_loop_main(int argc, char **argv) {
    if (argc != 4 && argc < 6) fail("usage: two_loop N w1 w2 [r b [seed] [scale]]");
    char none[] = "99", one[] = "1";
    char *set[] = {argv[0], argv[1], argv[2], argv[3], none, none, argc > 6 ? argv[6] : one, nullptr};
    if (program_main(7, set)) return 1;                                  // no such b: this only fills the tables
    if (argc > 7) two_scale = (u64)atol(argv[7]);
    charge[0] = fan<0>; charge[1] = fan<1>; charge[2] = fan<2>;
    if (argc == 4) return test();
    const int r = atoi(argv[4]), b = atoi(argv[5]);
    auto number = [&](int r, int b) { return b < 0 ? (size_t)0 : highest(r, b); };
    auto width = [&](int r, int b) { size_t h = number(r, b); return h ? h + h / 4 + 80 : (size_t)0; };
    const size_t K[3] = {width(r + 1, b), width(r + 1, b - 1), width(r + 1, b - 2)}, all = K[0] + K[1] + K[2];
    std::vector<Row> M;
    printf("(%d,%d) -> (%d,%d), ranks", r, b, r + 1, b - 2);
    for (int k = 2; k >= 0; k--) {
        if (size_t h = number(r, b - k)) {
            const size_t start = k > 1 ? K[0] + K[1] : k ? K[0] : 0;
            for (auto &x : build(r, b - k, h, K[k], k < 2 ? K[k + 1] : 0, k < 1 ? K[2] : 0)) {
                Row z(all, 0);
                std::copy(x.begin(), x.begin() + (all - start), z.begin() + start);
                M.push_back(z);
            }
        }
        auto copy = M;
        printf(" %zu", eliminate(copy, all));
    }
    printf("\n");
    return 0;
}

int main(){
 char s0[]="weights",n[]="4",w[]="6",b[]="99",s[]="1"; char* v[]={s0,n,w,w,b,b,s,nullptr};
 if(program_main(7,v)) return 1;
 int a[3]={},c[3]={};
 for(int ord=1;ord<=2;++ord){
 int lim=ord==1?8:4;
 auto rec=[&](auto&&self,int i,int left)->void{
 if(i==2*(ord+1)){printf("%d",ord);for(int j=0;j<=ord;++j)printf(" %d",a[j]);for(int j=0;j<=ord;++j)printf(" %d",c[j]);printf(" %llu\n",(unsigned long long)weight(ord,a,c));return;}
 for(int v=0;v<=left;++v){if(i<=ord)a[i]=v;else c[i-ord-1]=v;self(self,i+1,left-v);}
 };rec(rec,0,lim);
 }
}
