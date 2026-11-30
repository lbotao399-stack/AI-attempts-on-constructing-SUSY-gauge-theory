// Lower bounds for the Wilson action cost of a closed center-defect surface.
#include "../wilson_lattice.hpp"
#include <complex>
using Field=std::vector<std::array<std::complex<double>,12>>;
#include "certify.hpp"
#include <fstream>


namespace {
constexpr int plane[4][4]={{-1,0,1,2},{0,-1,3,4},{1,3,-1,5},{2,4,5,-1}};

// Four elementary three-cubes are incident to each plaquette in dimension four.
// Each closed defect set has an even number of faces in every such cube.
void improve_surface_price(const Lattice& l,std::vector<std::array<double,6>>& faces,int rounds,bool redistribute) {
    using namespace ward_cert;
    using Two=std::array<double,2>;
    std::vector<std::array<Two,4>> minima(l.volume);
    std::vector<std::array<double,6>> next(l.volume);
    for(int step=1;step<=rounds;++step) {
        int invalid=0;
        double lower=1;
        #pragma omp parallel reduction(|:invalid) reduction(min:lower)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int x=0;x<l.volume;++x) for(int i=0;i<4;++i)
                for(int j=i+1;j<4;++j) for(int k=j+1;k<4;++k) {
                    Two low{2,2};
                    auto add=[&](double value) {
                        if(value<low[0]) {low[1]=low[0];low[0]=value;}
                        else if(value<low[1]) low[1]=value;
                    };
                    add(faces[x][plane[i][j]]);
                    add(faces[l.neighbor[x][2*k]][plane[i][j]]);
                    add(faces[x][plane[i][k]]);
                    add(faces[l.neighbor[x][2*j]][plane[i][k]]);
                    add(faces[x][plane[j][k]]);
                    add(faces[l.neighbor[x][2*i]][plane[j][k]]);
                    minima[x][6-i-j-k]=low;
                }
            #pragma omp for schedule(static)
            for(int x=0;x<l.volume;++x) if(ok)
                for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) {
                    auto face=faces[x][plane[i][j]];
                    double sum=0;
                    for(int k=0;k<4;++k) if(k!=i && k!=j) {
                        int missing=6-i-j-k;
                        for(int base:{x,l.neighbor[x][2*k+1]}) {
                            auto low=minima[base][missing];
                            if(redistribute) {
                                // Every even subset containing the minimum contains another face.
                                // Any nonnegative dyadic transfer is admissible on this cube.
                                double transfer=0.5*(low[1]-low[0]);
                                sum=down(sum+(face==low[0]?transfer:-transfer));
                            } else {
                                sum=down(sum+(face==low[0]?low[1]:low[0]));
                            }
                        }
                    }
                    double price=redistribute ? down(face+down(0.25*sum)) :
                                               down(down(0.5*face)+down(0.125*sum));
                    next[x][plane[i][j]]=price;
                    lower=std::min(lower,price);
                }
        }
        if(invalid) throw std::runtime_error("Invalid price iteration environment");
        faces.swap(next);
        if((step&(step-1))==0 || step==rounds)
            std::cout<<(redistribute ? "surface_transfer " : "surface_price ")<<step<<" "<<std::hexfloat<<lower<<std::defaultfloat<<std::endl;
    }
}

void check(const Lattice& l) {
    using namespace ward_cert;
    std::vector<std::array<double,6>> faces(l.volume);
    std::vector<Interval> energy;
    if(std::getenv("WARD_WILSON_ENERGY")) energy.resize(l.volume);
    double smallest=1;
    int invalid=0;
    long long uncertain=0;
    #pragma omp parallel reduction(|:invalid) reduction(min:smallest) reduction(+:uncertain)
    {
        bool ok=environment_ok();
        if(!ok) invalid=1;
        #pragma omp for schedule(static)
        for(int x=0;x<l.volume;++x) if(ok) {
            for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu) {
                Quat q{Interval(1),Interval(0),Interval(0),Interval(0)};
                int at=x;
                for(int dir:{2*mu,2*nu,2*mu+1,2*nu+1}) {
                    int next=l.neighbor[at][dir];
                    auto link=l.link[dir%2?next:at][dir/2];
                    if(!valid(link)) {invalid=1;break;}
                    auto u=unit(link);
                    if(dir%2) for(int j=1;j<4;++j) u[j]=-u[j];
                    q=product(q,u);
                    at=next;
                }
                faces[x][plane[mu][nu]]=q[0].lo;
                smallest=std::min(smallest,q[0].lo);
                if(!energy.empty()) energy[x]=energy[x]+(Interval(1)-q[0]);
                if(q[0].lo<=0) ++uncertain;
            }
        }
    }
    if(invalid) throw std::runtime_error("Invalid field or interval environment");
    double cube_price=1,bond_price=6;
    #pragma omp parallel for reduction(min:cube_price,bond_price) schedule(static)
    for(int x=0;x<l.volume;++x) {
        for(int i=0;i<4;++i) {
            Interval total;
            for(int j=0;j<4;++j) if(i!=j) {
                total=total+Interval(faces[x][plane[i][j]])+
                    Interval(faces[l.neighbor[x][2*j+1]][plane[i][j]]);
            }
            bond_price=std::min(bond_price,total.lo);
        }
        for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) for(int k=j+1;k<4;++k) {
            std::array<double,6> edges = {
                faces[x][plane[i][j]],faces[l.neighbor[x][2*k]][plane[i][j]],
                faces[x][plane[i][k]],faces[l.neighbor[x][2*j]][plane[i][k]],
                faces[x][plane[j][k]],faces[l.neighbor[x][2*i]][plane[j][k]]
            };
            std::sort(edges.begin(),edges.end());
            cube_price=std::min(cube_price,scale(Interval(edges[0])+Interval(edges[1]),0.5).lo);
        }
    }
    std::cout<<std::hexfloat<<" face "<<smallest<<" cube_pair "<<cube_price
             <<" bond_sum "<<bond_price<<std::defaultfloat<<" nonpositive_lower "<<uncertain<<"\n";
    if(std::getenv("WARD_PARALLEL_SHEETS")) {
        const int area=l.side*l.side;
        std::vector<Interval> sheets(3*area);
        for(int x=0;x<l.volume;++x) {
            const int time=x%l.side;
            int stride=l.side;
            for(int i=1;i<4;++i) {
                const int coordinate=(x/stride)%l.side;
                auto& sheet=sheets[((i-1)*l.side+coordinate)*l.side+time];
                sheet=sheet+Interval(faces[x][plane[0][i]]);
                stride*=l.side;
            }
        }
        auto least=std::min_element(sheets.begin(),sheets.end(),
                                    [](Interval a,Interval b){return a.lo<b.lo;});
        std::cout<<"parallel_sheet_lower "<<sheets.size()<<" "<<area<<" "
                 <<std::hexfloat<<least->lo<<std::defaultfloat<<std::endl;
    }
    if(!energy.empty()) {
        Interval total;
        for(auto term:energy) total=total+term;
        std::cout<<"plaquette_energy "<<std::hexfloat<<total.lo<<" "<<total.hi<<std::defaultfloat<<std::endl;
    }
    if(const char* count=std::getenv("WARD_SURFACE_ROUNDS")) {
        int rounds=std::stoi(count);
        if(rounds<1 || rounds>256) throw std::runtime_error("Invalid surface certificate iteration count");
        if(std::getenv("WARD_SURFACE_TRANSFER")) {
            improve_surface_price(l,faces,rounds,true);
        } else {
            improve_surface_price(l,faces,rounds,false);
        }
    }
}
} // namespace

int main(int argc,char** argv) {
    if(argc==4 && std::string(argv[1])=="--links") {
        int n=std::stoi(argv[2]);
        if(n<3 || n>48) return 2;
        Lattice field(n,0,false);
        std::ifstream input(argv[3],std::ios::binary);
        input.read(reinterpret_cast<char*>(field.link.data()), field.link.size()*sizeof(field.link[0]));
        if(!input || input.peek()!=std::char_traits<char>::eof()) return 3;
        check(field);
        return 0;
    }
    if(argc!=5 && argc!=6) return 2;
    int n=std::stoi(argv[1]),hot=std::stoi(argv[3]),sweeps=std::stoi(argv[4]);
    auto seed=std::stoull(argv[2]);
    if(n<3 || n>48 || (hot!=0 && hot!=1) || sweeps<0) return 2;
    Lattice field(n,seed,hot);
    for(int i=0;i<sweeps;++i) field.sweep(4*std::log(double(n)));
    if(argc==6) {
        std::ofstream out(argv[5],std::ios::binary);
        out.write(reinterpret_cast<const char*>(field.link.data()),field.link.size()*sizeof(field.link[0]));
        if(!out) throw std::runtime_error("Gauge export failed");
    }
    std::cout<<"center "<<n<<" "<<seed<<" "<<hot<<" "<<sweeps;
    check(field);
    return 0;
}
