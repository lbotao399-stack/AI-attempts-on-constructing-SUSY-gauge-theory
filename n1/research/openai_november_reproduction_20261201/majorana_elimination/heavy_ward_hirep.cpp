// Compile against physical_period/ward.cpp at 375d6163, with strict binary64 arithmetic.
#define main original_ward_driver
#include "ward.cpp"
#undef main
#include <cstdint>
#include <cstring>

uint32_t read_u32(std::istream& f) {
    unsigned char b[4];
    if (!f.read(reinterpret_cast<char*>(b),4)) throw std::runtime_error("short header");
    return (uint32_t(b[0])<<24)|(uint32_t(b[1])<<16)|(uint32_t(b[2])<<8)|b[3];
}

double read_double(std::istream& f) {
    uint64_t b=uint64_t(read_u32(f))<<32;
    b|=read_u32(f);
    double x;
    std::memcpy(&x,&b,sizeof x);
    if (!std::isfinite(x)) throw std::runtime_error("nonfinite archive scalar");
    return x;
}

int main(int argc,char** argv) {
    if (argc!=4 || !ward_cert::environment_ok()) return 2;
    const int n=std::stoi(argv[2]),origin=std::stoi(argv[3]);
    if (n<6 || n>48 || n%3 || origin<0 || origin>=n) return 2;
    std::ifstream f(argv[1],std::ios::binary);
    if (read_u32(f)!=2) throw std::runtime_error("expected SU(2)");
    for (int i=0;i<4;++i)
        if (read_u32(f)!=unsigned(n)) throw std::runtime_error("unexpected lattice period");
    const double expected=read_double(f);
    Lattice lattice(n,1,false);
    double max_defect=0;
    std::array<double,4> max_rotation{};
    for (int t=0;t<n;++t) for (int x=0;x<n;++x)
      for (int y=0;y<n;++y) for (int z=0;z<n;++z) {
        const int site=(t-origin+n)%n+n*(x+n*(y+n*z));
        for (int mu=0; mu<4; ++mu) {
            auto& link=lattice.link[site][mu];
            const double w=read_double(f),i=read_double(f),j=read_double(f),k=read_double(f);
            // HiRep matrix is w I+i(i sigma_1-j sigma_2+k sigma_3).
            link={w,-i,j,-k};
            if (!ward_cert::valid(link)) throw std::runtime_error("invalid archive link");
            const auto q=ward_cert::unit(link);
            double squared=0;
            for (int i=1; i<4; ++i)
                squared=ward_cert::up(squared+ward_cert::square_upper(q[i]));
            max_rotation[mu]=std::max(max_rotation[mu],2*ward_cert::up(std::sqrt(squared)));
            max_defect=std::max(max_defect,std::abs(link.squared()-1));
        }
    }
    if (f.peek()!=std::char_traits<char>::eof() || max_defect>1e-10)
        throw std::runtime_error("archive length or unitarity check failed");
    long double total=0;
    #pragma omp parallel for reduction(+:total) schedule(static)
    for (int site=0;site<lattice.volume;++site)
        for (int mu=0;mu<4;++mu) for (int nu=mu+1;nu<4;++nu) {
            auto q=lattice.link[site][mu]*lattice.link[lattice.neighbor[site][2*mu]][nu]
                  *lattice.link[lattice.neighbor[site][2*nu]][mu].conjugate()
                  *lattice.link[site][nu].conjugate();
            total+=q.w;
        }
    const double plaquette=double(total/(6*lattice.volume));
    if (std::abs(plaquette-expected)>1e-10) throw std::runtime_error("plaquette checksum mismatch");
    std::cout<<std::setprecision(17)<<"converted "<<n<<" "<<origin<<" "<<plaquette<<" "<<expected
             <<" "<<max_defect<<" "<<(6*lattice.volume-total)<<std::endl;
    double perturbation=0;
    for (double radius:max_rotation)
        perturbation=ward_cert::up(perturbation+radius);
    // The donor computes its inverse bound from (offset + bare mass).
    // At m=-1/2, this offset gives the free singular floor minus the hop perturbation.
    const double offset=ward_cert::down(1.0-perturbation);
    if (!(offset>0.5)) throw std::runtime_error("flat-field sign path unproved");
    std::cout<<"adjoint_radii"<<std::hexfloat;
    for (double radius:max_rotation) std::cout<<' '<<radius;
    std::cout<<" lower "<<ward_cert::down(offset-0.5)<<std::defaultfloat<<std::endl;
    if (setenv("WARD_PLANE_GRAM","central",1)!=0) return 2;
    measure(lattice,-0.5,1e-13,2400,0,offset,ward_cert::Interval(-0.5));
}
