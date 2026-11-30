// Compact variational test for the real part of the full fine Wilson operator.
#include "../wilson_lattice.hpp"
#include <algorithm>
#include <complex>
using C=std::complex<double>;
using Spinor=std::array<C,12>;
using Field=std::vector<Spinor>;
#include "certify.hpp"

namespace {
using Color=std::array<double,3>;
using Rotation=std::array<double,9>;

class Patch {
    const Lattice& grid;
    const int side,volume;
    std::vector<int> sites;
    std::vector<std::array<int,4>> next;
    std::vector<std::array<Rotation,4>> rotations;

public:
    Patch(const Lattice& lattice,int size,std::array<int,4> start):
        grid(lattice),side(size),volume(size*size*size*size),sites(volume),
        next(volume),rotations(volume) {
        for(int i=0;i<volume;++i) {
            int site=0;
            for(int mu=0,stride=1,lattice_stride=1;mu<4;++mu,stride*=side,lattice_stride*=grid.side) {
                int offset=i/stride%side;
                site+=((start[mu]+offset)%grid.side)*lattice_stride;
                next[i][mu]=offset==side-1 ? -1 : i+stride;
            }
            sites[i]=site;
        }
        #pragma omp parallel for schedule(static)
        for(int i=0;i<volume;++i) {
            if(!ward_cert::environment_ok()) std::terminate();
            for(int mu=0;mu<4;++mu) {
                const auto& q=grid.link[sites[i]][mu];
                if(!ward_cert::valid(q)) std::terminate();
                auto rot=ward_cert::rotation(ward_cert::unit(q));
                double sign=(mu==0 && sites[i]%grid.side==grid.side-1) ? -1 : 1;
                for(int k=0;k<9;++k) rotations[i][mu][k]=sign*(rot[k].lo+rot[k].hi)*0.5;
            }
        }
    }

    void smooth(std::vector<Color>& field,int iterations) const {
        std::vector<Color> previous(volume),out(volume);
        for(int it=0;it<iterations;++it) {
            double max_component=0;
            #pragma omp parallel for reduction(max:max_component) schedule(static)
            for(int i=0;i<volume;++i) {
                Color v{};
                for(int mu=0,stride=1;mu<4;++mu,stride*=side) {
                    int j=next[i][mu];
                    if(j>=0) {
                        const auto& r=rotations[i][mu];
                        for(int a=0;a<3;++a) for(int b=0;b<3;++b) v[a]+=r[3*a+b]*field[j][b];
                    }
                    if(i/stride%side>0) {
                        const auto& r=rotations[i-stride][mu];
                        for(int a=0;a<3;++a) for(int b=0;b<3;++b) v[a]+=r[3*b+a]*field[i-stride][b];
                    }
                }
                for(int a=0;a<3;++a) {
                    // Map the interval [1/4,8] of the Dirichlet half-Laplacian to [1,-1].
                    double mapped=(field[i][a]/4.0+v[a])/(31.0/4.0);
                    out[i][a]=it==0 ? mapped : 2*mapped-previous[i][a];
                    max_component=std::max(max_component,std::abs(out[i][a]));
                }
            }
            if(!(max_component>0)) throw std::runtime_error("Zero trial");
            if(it%20==19) {
                #pragma omp parallel for schedule(static)
                for(int i=0;i<volume;++i) for(int a=0;a<3;++a) {
                    out[i][a]/=max_component;
                    field[i][a]/=max_component;
                }
            }
            previous.swap(field);
            field.swap(out);
        }
    }

    double certify(const std::vector<Color>& field) const {
        using namespace ward_cert;
        std::vector<double> energies(volume),norms(volume);
        #pragma omp parallel for schedule(static)
        for(int i=0;i<volume;++i) {
            if(!environment_ok()) std::terminate();
            Interval energy,norm;
            for(double v:field[i]) norm=norm+Interval(v)*Interval(v);
            for(int mu=0,stride=1;mu<4;++mu,stride*=side) {
                int j=next[i][mu];
                // Zero extension charges both outer faces. Interior links occur once.
                if(i/stride%side==0) energy=energy+norm;
                if(j<0) { energy=energy+norm; continue; }
                auto r=rotation(unit(grid.link[sites[i]][mu]));
                bool seam=mu==0 && sites[i]%grid.side==grid.side-1;
                for(int a=0;a<3;++a) {
                    Interval e(field[i][a]);
                    for(int b=0;b<3;++b) {
                        auto term=r[3*a+b]*Interval(field[j][b]);
                        e=seam ? e+term : e-term;
                    }
                    energy=energy+Interval(square_upper(e));
                }
            }
            energies[i]=energy.hi; norms[i]=norm.lo;
        }
        double energy=0,norm=0;
        for(int i=0;i<volume;++i) {
            energy=up(energy+energies[i]); norm=down(norm+norms[i]);
        }
        if(!(norm>0 && std::isfinite(energy))) throw std::runtime_error("Invalid enclosure");
        return up(energy/(2*norm));
    }
};

}

int main(int argc,char** argv) {
    if(argc!=8) return 2;
    int n=std::stoi(argv[1]),seed=std::stoi(argv[2]),hot=std::stoi(argv[3]),sweeps=std::stoi(argv[4]);
    int side=std::stoi(argv[5]),iterations=std::stoi(argv[6]),count=std::stoi(argv[7]);
    if(!ward_cert::environment_ok() || n<6 || n>108 || side<2 || side>32 || side>=n ||
       (hot!=0 && hot!=1) || sweeps<0 || iterations<0 || count<1) return 2;
    Lattice grid(n,seed,hot);
    for(int s=0;s<sweeps;++s) grid.sweep(4*std::log(double(n)));
    std::cout<<"dirichlet "<<n<<" "<<seed<<" "<<hot<<" "<<sweeps<<" "<<side<<" "<<iterations<<" "<<count<<"\n";
    std::mt19937_64 rng(941);
    for(int p=0;p<count;++p) {
        std::array<int,4> start;
        for(int& coordinate:start) coordinate=int(rng()%n);
        Patch patch(grid,side,start);
        int size=side*side*side*side;
        std::vector<Color> field(size);
        for(auto& v:field) for(double& c:v) c=(rng()&1) ? 1.0 : -1.0;
        patch.smooth(field,iterations);
        std::cout<<"upper "<<p;
        for(int coordinate:start) std::cout<<" "<<coordinate;
        std::cout<<" "<<std::hexfloat<<patch.certify(field)<<std::defaultfloat<<"\n";
    }
}
