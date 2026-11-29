// Read an exact-dyadic small test field and four supplied spinor columns.
#include "../wilson_lattice.hpp"
#include <complex>
#include <fstream>
using Field=std::vector<std::array<std::complex<double>,12>>;
#include "certify.hpp"
#include "spatial_gap.hpp"

int main(int argc,char** argv) {
    if(argc!=3 && argc!=4) return 2;
    std::ifstream input(argv[1],std::ios::binary);
    Lattice lattice(std::stoi(argv[2]),7,false);
    auto read=[&] {
        double value;
        if(!input.read(reinterpret_cast<char*>(&value),sizeof(value))) throw std::runtime_error("Bad fixture");
        return value;
    };
    for(auto& site:lattice.link) for(auto& q:site) q={read(),read(),read(),read()};
    ward_cert::Certificate cert;
    if(argc==4) {
        auto bound=ward_cert::spatial_gap(lattice);
        std::cout<<"spatial_gap "<<std::hexfloat<<bound<<std::defaultfloat<<"\n";
        cert=ward_cert::Certificate(std::stoi(argv[3]),bound);
    }
    for(int col=0;col<4;++col) {
        Field x(lattice.volume);
        for(auto& site:x) for(auto& z:site) {
            double re=read(),im=read();
            z={re,im};
        }
        cert.add_column(lattice,col,x);
        if(std::getenv("WARD_TEST_SINK_BOUNDS")) {
            std::cout<<"sink_norms "<<col<<std::hexfloat;
            for(double v:cert.sink_norms(lattice,col)) std::cout<<" "<<v;
            std::cout<<std::defaultfloat<<"\n";
            for(int ch=0;ch<3;++ch) {
                auto dual=cert.dual_bounds(lattice,ch,col,x);
                std::cout<<"dual_test "<<col<<" "<<ch<<std::hexfloat<<" "<<dual[0]<<" "<<dual[1]
                         <<std::defaultfloat<<"\n";
            }
            std::cout<<"sink_bounds "<<col<<std::hexfloat;
            for(double v:cert.sink_bounds(lattice,x)) std::cout<<" "<<v;
            std::cout<<std::defaultfloat<<"\n";
        }
    }
    if(input.peek()!=std::ifstream::traits_type::eof()) return 3;
    cert.print(std::cout);
}
