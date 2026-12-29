// Exact row ranks modulo 2^31 - 19.  argv[1] = number of columns.
// Input rows "n k_1 v_1 ... k_n v_n"; a line "E" prints the rank of all rows read so far.
// Used by check_physical.py --cxx for the larger bidegrees.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
typedef uint64_t u64;
static const u64 P = 2147483629ULL;

static u64 inverse(u64 a) {
    u64 r = 1;
    for (u64 e = P - 2; e; e >>= 1, a = a * a % P)
        if (e & 1) r = r * a % P;
    return r;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int cols = atoi(argv[1]);
    std::vector<std::vector<std::pair<int, uint32_t>>> pivot(cols);
    std::vector<u64> row(cols, 0);
    size_t rank = 0;
    char token[16];
    while (scanf("%15s", token) == 1) {
        if (token[0] == 'E') {
            printf("%zu\n", rank);
            continue;
        }
        const int n = atoi(token);
        int low = cols;
        for (int i = 0; i < n; i++) {
            int k;
            unsigned long v;
            if (scanf("%d %lu", &k, &v) != 2 || k < 0 || k >= cols) return 3;
            row[k] = (row[k] + v) % P;
            low = std::min(low, k);
        }
        for (int k = low; k < cols; k++) {
            if (!row[k]) continue;
            if (pivot[k].empty()) {
                const u64 inv = inverse(row[k]);
                for (int j = k; j < cols; j++)
                    if (row[j]) {
                        pivot[k].push_back({j, (uint32_t)(row[j] * inv % P)});
                        row[j] = 0;
                    }
                pivot[k].shrink_to_fit();
                rank++;
                break;
            }
            const u64 m = P - row[k];
            for (const auto &e : pivot[k]) row[e.first] = (row[e.first] + m * e.second) % P;
        }
    }
    return 0;
}
