// Neumann 3^4 cells, including the original temporal links. The interval
// Cholesky residual is shared with the spatial certificate in PR 207.
#include "../wilson_lattice.hpp"
#include <complex>
#include <fstream>
using Spinor = std::array<std::complex<double>,12>;
using C = std::complex<double>;
using Field = std::vector<Spinor>;
#include "certify.hpp"
#include "neumann_columns.hpp"

struct FourBox : ward_neumann::Box {
    FourBox() : Box(3) {
        dim = 3*81;
        width = 3*27+3;
        entries.resize(dim*width);
        factor.resize(dim*width);
    }

    void load_four(const Lattice& grid, int block) {
        using ward_cert::Interval;
        constexpr int local_stride[] = {1,3,9,27};
        constexpr int torus_stride[] = {1,36,1296,46656};
        int root[4];
        for (int axis=0; axis<4; ++axis) {
            root[axis] = (3*(block%12)+35)%36;
            block /= 12;
        }
        std::fill(entries.begin(),entries.end(),Interval{});
        for (int i=0; i<81; ++i) {
            int site = 0;
            for (int axis=0; axis<4; ++axis)
                site += torus_stride[axis]*((root[axis]+i/local_stride[axis]%3)%36);
            for (int axis=0; axis<4; ++axis) {
                if (i/local_stride[axis]%3 == 2) continue;
                auto q = grid.link[site][axis];
                if (!ward_cert::valid(q)) throw std::runtime_error("Invalid link");
                auto rot = ward_cert::rotation(ward_cert::unit(q));
                int j = i + local_stride[axis];
                for (int k=0; k<3; ++k) {
                    for (int v : {i,j}) {
                        auto& d = entries[slot(3*v+k,3*v+k)];
                        d = Interval(d.lo+0.5);
                    }
                    for (int l=0; l<3; ++l)
                        entries[slot(3*j+l,3*i+k)] = -ward_cert::scale(rot[3*k+l],0.5);
                }
            }
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=2 || !ward_cert::environment_ok()) return 2;
    Lattice grid(36,0,false);
    static_assert(sizeof(grid.link[0])==16*sizeof(double));
    std::ifstream in(argv[1],std::ios::binary);
    in.read(reinterpret_cast<char*>(grid.link.data()),grid.volume*sizeof(grid.link[0]));
    if (!in || in.peek()!=std::ifstream::traits_type::eof()) return 3;
    constexpr int count=12*12*12*12;
    std::vector<int> floors(count);
    int failed=0;
    #pragma omp parallel reduction(|:failed)
    {
        FourBox box;
        if (!ward_cert::environment_ok()) failed=1;
        #pragma omp for schedule(static)
        for (int i=0;i<count;++i) {
            box.load_four(grid,i);
            // Try the largest requested shift, then smaller shifts on hard cells.
            for (int shift : {64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4}) {
                if (!box.propose(shift/1024.0)) continue;
                double lower=box.certified(shift/1024.0);
                if (!std::isfinite(lower)) failed=1;
                else floors[i]=int(std::ldexp(std::clamp(lower,0.,0.25),20));
                break;
            }
        }
    }
    if(failed) return 4;
    for(int value : floors) std::cout<<value<<'\n';
}
