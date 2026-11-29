// First two inverse-mass coefficients of the centered physical Ward rows.
#include "../wilson_lattice.hpp"
#include <complex>
#include <fstream>
using Field = std::vector<std::array<std::complex<double>,12>>;
#include "certify.hpp"

namespace {
using namespace ward_cert;
using Spin = std::array<Complex,12>;
using Slice = std::vector<Spin>;
using Rows = std::array<std::array<std::array<Interval,2>,2>,2>;

Spin future(const Rotation& r,const Spin& input) {
    Spin out{};
    for(int s=0;s<2;++s) for(int i=0;i<3;++i) for(int j=0;j<3;++j)
        out[3*s+i]=out[3*s+i]+r[3*j+i]*input[3*s+j];
    return out;
}

Spin spatial(const Lattice& field,const std::vector<std::array<Rotation,4>>& rotation,
             int x,const Slice& input) {
    Spin out{};
    for(int dir=2;dir<8;++dir) {
        const int mu=dir/2,back=dir%2,y=field.neighbor[x][dir];
        const auto& r=rotation[back?y:x][mu];
        const Spin& v=input[y/field.side];
        for(int s=0;s<4;++s) for(int j=0;j<3;++j) {
            auto projected=half(v[3*s+j]+phase_times(v[3*columns[mu][s]+j],
                                                     phases[mu][s]+(back?0:2)));
            for(int i=0;i<3;++i)
                out[3*s+i]=out[3*s+i]+r[back?3*j+i:3*i+j]*projected;
        }
    }
    return out;
}

Rows measure(const Lattice& lattice) {
    const int n=lattice.side,spatial_size=lattice.volume/n,distance=n/3-1;
    std::vector<Planes> planes(lattice.volume);
    std::vector<std::array<Rotation,4>> rotations(lattice.volume);
    int invalid=0;
    #pragma omp parallel reduction(|:invalid)
    {
        if(!environment_ok()) invalid=1;
        #pragma omp for schedule(static)
        for(int x=0;x<lattice.volume;++x) {
            for(int mu=0;mu<4;++mu) {
                if(!valid(lattice.link[x][mu])) invalid=1;
                rotations[x][mu]=rotation(unit(lattice.link[x][mu]));
            }
            planes[x]=curvature(lattice,x);
        }
    }
    if(invalid) throw std::runtime_error("Invalid links or interval environment");
    Rows total{};
    Slice straight(spatial_size),inserted(spatial_size),next(spatial_size),next_inserted(spatial_size);
    for(int origin=0;origin<n;++origin) for(int col=0;col<4;++col) {
        #pragma omp parallel for schedule(static)
        for(int x=0;x<spatial_size;++x) for(int i=0;i<12;++i)
            straight[x][i]=entry(planes[n*x+origin],0,i/3,col,i%3);
        #pragma omp parallel for schedule(static)
        for(int x=0;x<spatial_size;++x)
            inserted[x]=spatial(lattice,rotations,n*x+origin,straight);
        for(int hop=1;hop<=distance;++hop) {
            const int last=(origin+hop-1)%n,now=(origin+hop)%n;
            #pragma omp parallel for schedule(static)
            for(int x=0;x<spatial_size;++x) {
                const auto& r=rotations[n*x+last][0];
                next[x]=future(r,straight[x]);
                next_inserted[x]=future(r,inserted[x]);
            }
            #pragma omp parallel for schedule(static)
            for(int x=0;x<spatial_size;++x) {
                auto extra=spatial(lattice,rotations,n*x+now,next);
                for(int i=0;i<12;++i) next_inserted[x][i]=next_inserted[x][i]+extra[i];
            }
            straight.swap(next);
            inserted.swap(next_inserted);
        }
        std::vector<Rows> partial(omp_get_max_threads());
        #pragma omp parallel for schedule(static)
        for(int x=0;x<spatial_size;++x) {
            auto& rows=partial[omp_get_thread_num()];
            const auto& leaf=planes[n*x+(origin+distance)%n];
            for(int channel=1;channel<=2;++channel) for(int i=0;i<12;++i) {
                auto row=entry(leaf,channel,col,i/3,i%3);
                for(int order=0;order<2;++order) {
                    const auto& v=order?inserted[x][i]:straight[x][i];
                    auto term=row.re*v.re-row.im*v.im;
                    auto& pair=rows[order][channel-1];
                    pair[0]=pair[0]+term;
                    pair[1]=pair[1]+(col<2?term:-term);
                }
            }
        }
        for(const auto& part:partial) for(int k=0;k<2;++k) for(int ch=0;ch<2;++ch)
            for(int j=0;j<2;++j) total[k][ch][j]=total[k][ch][j]+part[k][ch][j];
    }
    for(auto& order:total) for(auto& channel:order) for(auto& value:channel)
        value=divide(value,2.0*lattice.volume);
    return total;
}
}

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    const int n=std::stoi(argv[1]),hot=std::stoi(argv[3]),sweep=std::stoi(argv[4]);
    if(n<9 || n>48 || n%3 || (hot!=0 && hot!=1) || sweep<0) return 2;
    const auto seed=std::stoull(argv[2]);
    Lattice lattice(n,seed,hot);
    for(int i=0;i<sweep;++i) lattice.sweep(4*std::log(double(n)));
    std::ofstream out(argv[5],std::ios::binary);
    out.write(reinterpret_cast<const char*>(lattice.link.data()),sizeof(lattice.link[0])*lattice.volume);
    out.close();
    if(!out) throw std::runtime_error("Gauge export failed");
    auto rows=measure(lattice);
    std::cout<<"heavy "<<n<<" "<<seed<<" "<<hot<<" "<<sweep<<"\n";
    for(int k=0;k<2;++k) for(int ch=0;ch<2;++ch) {
        std::cout<<"coefficient "<<k<<" "<<ch+1<<std::hexfloat;
        for(const auto& v:rows[k][ch]) {
            if(!std::isfinite(v.lo) || !std::isfinite(v.hi) || v.hi<v.lo)
                throw std::runtime_error("Invalid row enclosure");
            std::cout<<" "<<v.lo<<" "<<v.hi;
        }
        std::cout<<"\n";
    }
}
