// One certified spatial floor per 3^3 box of the saved period-36 field.
#include "../wilson_lattice.hpp"
#include <algorithm>
#include <complex>
#include <fstream>
using Spinor = std::array<std::complex<double>,12>;
using C = std::complex<double>;
using Field = std::vector<Spinor>;
#include "certify.hpp"
#include "neumann_columns.hpp"

int main(int argc, char** argv) {
    if (argc != 2 || !ward_cert::environment_ok()) return 2;
    Lattice grid(36, 0, false);
    static_assert(sizeof(grid.link[0]) == 16*sizeof(double));
    std::ifstream in(argv[1], std::ios::binary);
    in.read(reinterpret_cast<char*>(grid.link.data()), grid.volume*sizeof(grid.link[0]));
    if (!in || in.peek() != std::ifstream::traits_type::eof()) return 3;
    constexpr int boxes = 36*12*12*12;
    std::vector<int> floors(boxes);
    int invalid = 0;
    #pragma omp parallel reduction(|:invalid)
    {
        ward_neumann::Box box(3);
        if (!ward_cert::environment_ok()) invalid = 1;
        #pragma omp for schedule(static)
        for (int i=0; i<boxes; ++i) {
            // Unwrap each centered nine-cell from -4 to +4 about a multiple of 9.
            int col = i/36;
            int t = (i%36 + 32)%36;
            int x = (3*(col%12) + 32)%36;
            int y = (3*(col/12%12) + 32)%36;
            int z = (3*(col/144) + 32)%36;
            box.load(grid, t+36*(x+36*(y+36*z)));
            int lo = 0, hi = 257;
            while (hi-lo>1) {
                int mid = (hi+lo)/2;
                if (box.propose(mid/1024.0)) lo = mid;
                else hi = mid;
            }
            if (lo && box.propose(lo/1024.0)) {
                double lower = box.certified(lo/1024.0);
                if (!std::isfinite(lower)) invalid = 1;
                else floors[i] = int(std::ldexp(std::clamp(lower, 0., 0.25), 20));
            }
        }
    }
    if (invalid) return 4;
    for (int value : floors) std::cout << value << '\n';
}
