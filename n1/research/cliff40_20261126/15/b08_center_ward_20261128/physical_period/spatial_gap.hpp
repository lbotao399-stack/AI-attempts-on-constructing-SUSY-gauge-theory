#pragma once

// Include after certify.hpp. All loops lie in one spatial time slice.
namespace ward_cert {

inline double spatial_gap(const Lattice& lattice) {
    std::vector<std::array<Quat,3>> links(lattice.volume);
    int invalid=0;
    double minimum=1;
    #pragma omp parallel reduction(|:invalid) reduction(min:minimum)
    {
        bool ok=environment_ok();
        if(!ok) invalid=1;
        #pragma omp for schedule(static)
        for(int site=0;site<lattice.volume;++site) for(int mu=1;mu<4;++mu) {
            auto q=lattice.link[site][mu];
            if(!ok || !valid(q)) { invalid=1; continue; }
            links[site][mu-1]=unit(q);
        }
        #pragma omp for schedule(static)
        for(int site=0;site<lattice.volume;++site) if(ok) {
            std::array<Interval,3> diagonal{},off{};
            for(int mu=1;mu<4;++mu) for(int nu=mu+1;nu<4;++nu) {
                int cycle[]={2*mu,2*nu,2*mu+1,2*nu+1};
                for(int start=0;start<4;++start) {
                    Quat loop{};
                    int x=site;
                    for(int step=0;step<4;++step) {
                        int dir=cycle[(start+step)%4];
                        int y=lattice.neighbor[x][dir];
                        auto q=links[(dir%2)?y:x][dir/2-1];
                        if(dir%2) for(int j=1;j<4;++j) q[j]=-q[j];
                        loop=step ? product(loop,q) : q;
                        x=y;
                    }
                    for(int j=0;j<3;++j) {
                        diagonal[j]=diagonal[j]+loop[1+j]*loop[1+j];
                        off[j]=off[j]+loop[1+j]*loop[1+(j+1)%3];
                    }
                }
            }
            Interval trace=diagonal[0]+diagonal[1]+diagonal[2],second;
            for(int j=0;j<3;++j)
                second=second+diagonal[j]*diagonal[(j+1)%3]-off[j]*off[j];
            double bound=0;
            if(second.lo>0 && trace.hi>0)
                bound=std::max(0.0,down(second.lo/up(32*trace.hi)));
            minimum=std::min(minimum,bound);
        }
    }
    if(invalid) throw std::runtime_error("Invalid spatial field or interval environment");
    return minimum;
}
} // namespace ward_cert
