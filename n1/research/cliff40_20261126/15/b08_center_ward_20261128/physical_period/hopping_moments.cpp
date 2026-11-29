// Deterministic Wilson hopping traces of closed paths; the plan includes spin traces.
#include "../wilson_lattice.hpp"
#include <complex>
#include <fstream>
#include <string>
using Field=std::vector<std::array<std::complex<double>,12>>;
#include "certify.hpp"
#include "spatial_gap.hpp"

int main(int argc,char** argv) {
    if(argc!=6 && argc!=7) return 2;
    int n=std::stoi(argv[1]),hot=std::stoi(argv[3]),sweeps=std::stoi(argv[4]);
    if(n<9 || n>48 || hot<0 || hot>1 || sweeps<0) return 2;
    auto seed=std::stoull(argv[2]);
    Lattice field(n,seed,hot);
    for(int i=0;i<sweeps;++i) field.sweep(4*std::log(double(n)));
    if(argc==7) {
        std::ofstream out(argv[6],std::ios::binary);
        out.write(reinterpret_cast<const char*>(field.link.data()),field.link.size()*sizeof(field.link[0]));
        if(!out) throw std::runtime_error("Gauge export failed");
    }
    double gap=ward_cert::spatial_gap(field);
    int invalid=0;
    #pragma omp parallel reduction(|:invalid)
    {
        bool ok=ward_cert::environment_ok();
        if(!ok) invalid=1;
        #pragma omp for schedule(static)
        for(int x=0;x<field.volume;++x) if(ok) for(auto& q:field.link[x]) {
            if(!ward_cert::valid(q)) {invalid=1;continue;}
            auto exact=ward_cert::unit(q);
            q=q*(1/std::sqrt(q.squared()));
            double value[]={q.w,q.x,q.y,q.z};
            for(int i=0;i<4;++i) {
                auto diff=exact[i]-ward_cert::Interval(value[i]);
                if(!(ward_cert::max_abs(diff)<0x1p-47)) invalid=1;
            }
        }
    }
    if(invalid) throw std::runtime_error("Invalid normalization or floating-point environment");
    std::ifstream plan(argv[5]);
    if(!plan) throw std::runtime_error("Missing hopping plan");
    std::string word;
    int weight;
    std::cout<<"moments "<<n<<" "<<seed<<" "<<hot<<" "<<sweeps<<" "<<std::hexfloat<<gap<<std::defaultfloat<<"\n";
    while(plan>>word>>weight) {
        if(word.size()<4 || word.size()>8 || word.size()%2 || std::abs(weight)>8 || !weight) return 2;
        std::vector<int> directions;
        for(char c:word) {
            if(c<'0' || c>'7') return 2;
            directions.push_back(c-'0');
        }
        long long total=0;
        int bad=0;
        #pragma omp parallel for reduction(+:total) reduction(|:bad) schedule(static)
        for(int x=0;x<field.volume;++x) {
            int at=x;
            Quaternion q=identity;
            for(int d:directions) {
                int next=field.neighbor[at][d];
                auto u=field.link[(d%2)?next:at][d/2];
                q=q*((d%2)?u.conjugate():u);
                at=next;
            }
            double trace=4*q.w*q.w-1;
            if(at!=x || !(std::abs(trace)<4)) {bad=1;continue;}
            total+=std::llround(trace*0x1p30);
        }
        if(bad) throw std::runtime_error("Invalid loop result");
        std::cout<<word<<" "<<weight<<" "<<total<<"\n";
    }
    if(!plan.eof()) throw std::runtime_error("Invalid hopping plan");
    return 0;
}
