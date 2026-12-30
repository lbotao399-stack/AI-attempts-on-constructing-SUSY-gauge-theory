// Signed numbers (even minus odd ghosts) of rotation scalars among the gauge singlets of Sp(2n) at p^w q^w, for 0..B letters b.
// They are also the signed numbers of tree classes. Exact integers, from characters.    usage: signed_sp n w B
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef long long ll;
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    const int n = atoi(argv[1]), w = atoi(argv[2]), B = atoi(argv[3]), M = 4 * w + 2 * n + 4;     // weights modulo M do not wrap
    size_t size = 1;
    for (int i = 0; i < n; i++) size *= M;
    std::vector<std::vector<int>> roots;
    for (int i = 0; i < n; i++) for (int s : {1, -1}) {
        std::vector<int> v(n, 0); v[i] = 2 * s; roots.push_back(v);
        for (int j = i + 1; j < n; j++) for (int t : {1, -1}) { std::vector<int> u(n, 0); u[i] = s; u[j] = t; roots.push_back(u); }
    }
    auto moved = [&](const std::vector<int> &v) {
        std::vector<size_t> to(size);
        for (size_t i = 0; i < size; i++) {
            size_t r = i, out = 0, p = 1;
            for (int k = 0; k < n; k++) { out += (r % M + v[k] + M) % M * p; r /= M; p *= M; }
            to[i] = out;
        }
        return to;
    };
    std::vector<std::vector<size_t>> shift;
    for (auto &r : roots) shift.push_back(moved(r));
    for (int i = 0; i < n; i++) shift.push_back(moved(std::vector<int>(n, 0)));
    const int P = w + 2, Q = w + 1;
    std::vector<std::vector<ll>> X((size_t)P * Q * (B + 1), std::vector<ll>(size, 0));
    auto at = [&](int x, int y, int b) -> std::vector<ll> & { return X[((size_t)x * Q + y) * (B + 1) + b]; };
    at(0, 0, 0)[0] = 1;
    for (size_t r = 0; r < roots.size(); r++) {                        // the density: positive roots
        int k = 0;
        while (!roots[r][k]) k++;
        if (roots[r][k] < 0) continue;
        std::vector<ll> old = at(0, 0, 0);
        for (size_t i = 0; i < size; i++) at(0, 0, 0)[shift[r][i]] -= old[i];
    }
    for (int k = 0; k < 2 && k <= B; k++) for (int m = k; m < P; m++) for (int l = k; l < Q; l++) if (m + l) for (auto &to : shift)
        for (int step = 0; step < (k ? B : 1); step++)                 // a ghost: descending weights; a letter b: ascending number of b
            for (int x = P - 1; x >= m; x--) for (int y = Q - 1; y >= l; y--) for (int b = k ? step + 1 : 0; b <= (k ? step + 1 : B); b++) {
                auto &out = at(x, y, b), &in = at(x - m, y - l, b - k);
                for (size_t i = 0; i < size; i++) if (in[i]) out[to[i]] += k ? in[i] : -in[i];
            }
    for (int b = 0; b <= B; b++) printf("%lld ", at(w, w, b)[0] - at(w + 1, w - 1, b)[0]);
    printf("\n");
}
