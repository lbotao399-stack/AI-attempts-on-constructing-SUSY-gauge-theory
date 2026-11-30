// Complete one-history separated Ward readouts with a matrix-free Wilson solve.
#include "../wilson_lattice.hpp"
#include <algorithm>
#include <complex>
#include <fstream>
#include <string>
#include <sstream>
#include <optional>
using C = std::complex<double>;
using Spinor = std::array<C,12>;
using Field = std::vector<Spinor>;
using Rotation = std::array<double,9>;
#include "certify.hpp"
#include "spatial_gap.hpp"
#include "neumann_columns.hpp"

namespace {
constexpr int perm[4][4] = {{0,1,2,3},{3,2,1,0},{3,2,1,0},{2,3,0,1}};
// Entries of the Euclidean gamma matrices as powers of i.
constexpr int phase[4][4] = {{0,0,2,2},{1,1,3,3},{0,2,2,0},{1,3,3,1}};

inline C quarter(C z, int p) {
    switch (p & 3) {
        case 0: return z;
        case 1: return {-z.imag(),z.real()};
        case 2: return -z;
        default: return {z.imag(),-z.real()};
    }
}

Rotation adjoint(Quaternion q) {
    double v[] = {q.x,q.y,q.z};
    Rotation r{};
    for (int i=0;i<3;++i) for (int j=0;j<3;++j)
        r[3*i+j] = 2*v[i]*v[j] + (i==j ? 2*q.w*q.w-1 : 0);
    for (int i=0;i<3;++i) {
        int j=(i+1)%3,k=(i+2)%3;
        r[3*i+j]-=2*q.w*v[k];
        r[3*j+i]+=2*q.w*v[k];
    }
    return r;
}

struct Wilson {
    const Lattice& grid;
    std::vector<std::array<Rotation,4>> rot;
    double mass;
    Wilson(const Lattice& l,double m):grid(l),rot(l.volume),mass(m) {
        #pragma omp parallel for schedule(static)
        for (int x=0;x<l.volume;++x) for(int mu=0;mu<4;++mu)
            rot[x][mu]=adjoint(l.link[x][mu]);
    }
    void apply(const Field& input, Field& output) const {
        #pragma omp parallel for schedule(static)
        for(int x=0;x<grid.volume;++x) {
            Spinor out;
            for(int j=0;j<12;++j) out[j]=(4+mass)*input[x][j];
            for(int d=0;d<8;++d) {
                int mu=d/2, backwards=d%2, y=grid.neighbor[x][d];
                int eigen=backwards ? 1 : -1;
                bool seam=mu==0 && (backwards ? x%grid.side==0 : x%grid.side==grid.side-1);
                const auto& r=rot[backwards ? y : x][mu];
                for(int half=0;half<2;++half) {
                    int s=half+(mu==0 && eigen<0 ? 2 : 0), other=perm[mu][s];
                    C v[3];
                    for(int c=0;c<3;++c) {
                        v[c]=input[y][3*s+c];
                        if(mu) v[c]=0.5*(v[c]+quarter(input[y][3*other+c],phase[mu][s]+(eigen<0?2:0)));
                    }
                    for(int c=0;c<3;++c) {
                        C value=backwards ? r[c]*v[0]+r[3+c]*v[1]+r[6+c]*v[2]
                                          : r[3*c]*v[0]+r[3*c+1]*v[1]+r[3*c+2]*v[2];
                        if(seam) value=-value;
                        out[3*s+c]-=value;
                        if(mu) out[3*other+c]-=quarter(value,phase[mu][other]+(eigen<0?2:0));
                    }
                }
            }
            output[x]=out;
        }
    }
};

C inner(const Field& x,const Field& y) {
    double re=0,im=0;
    #pragma omp parallel for reduction(+:re,im) schedule(static)
    for(size_t i=0;i<x.size();++i) for(int j=0;j<12;++j) {
        C z=std::conj(x[i][j])*y[i][j];
        re+=z.real(); im+=z.imag();
    }
    return {re,im};
}
double norm(const Field& x) { return std::sqrt(inner(x,x).real()); }

#include "sea_trace.hpp"

void difference(Field& out,const Field& a,C mult,const Field& b) {
    #pragma omp parallel for schedule(static)
    for(size_t i=0;i<a.size();++i) for(int j=0;j<12;++j) out[i][j]=a[i][j]-mult*b[i][j];
}

struct Solve { int iterations; double residual,source_norm; };

Solve solve(const Wilson& d,const Field& b,Field& x,double tol,int limit) {
    const auto n=b.size();
    Field r(n),shadow(n),p(n),v(n),s(n),t(n);
    double bn=norm(b);
    if(bn==0) { x=Field(n); return {0,0,0}; }
    int used=0;
    while(used<limit) {
        d.apply(x,t); difference(r,b,1.0,t);
        double rn=norm(r);
        if(rn<=tol*bn) return {used,rn,bn};
        shadow=r; p=r;
        C previous=1,alpha=1,omega=1;
        // A fresh true residual resets the shadow system after each block.
        for(int k=0;k<96 && used<limit;++k) {
            ++used;
            C rho=inner(shadow,r);
            if(std::abs(rho)==0) break;
            if(k) {
                C beta=(rho/previous)*(alpha/omega);
                #pragma omp parallel for schedule(static)
                for(size_t i=0;i<n;++i) for(int j=0;j<12;++j)
                    p[i][j]=r[i][j]+beta*(p[i][j]-omega*v[i][j]);
            }
            d.apply(p,v);
            C den=inner(shadow,v);
            if(std::abs(den)==0) break;
            alpha=rho/den;
            difference(s,r,alpha,v);
            #pragma omp parallel for schedule(static)
            for(size_t i=0;i<n;++i) for(int j=0;j<12;++j) x[i][j]+=alpha*p[i][j];
            if(norm(s)<=tol*bn) break;
            d.apply(s,t);
            double t2=inner(t,t).real();
            if(!(t2>0)) break;
            omega=inner(t,s)/t2;
            if(std::abs(omega)==0) break;
            #pragma omp parallel for schedule(static)
            for(size_t i=0;i<n;++i) for(int j=0;j<12;++j) x[i][j]+=omega*s[i][j];
            difference(r,s,omega,t);
            if(norm(r)<=tol*bn) break;
            previous=rho;
        }
    }
    d.apply(x,t); difference(r,b,1.0,t);
    double residual=norm(r);
    if(!(residual<=tol*bn)) throw std::runtime_error("Failed true residual at iteration limit");
    return {used,residual,bn};
}

// Column input and row output of gamma_mu gamma_nu at a fixed colour.
C curvature_entry(int row,int col,int color,int sink,
                  const std::array<Quaternion,6>& leaves) {
    C z=0; int plane=0;
    for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu,++plane) {
        const auto& q=leaves[plane];
        double f=color==0?q.x:color==1?q.y:q.z;
        if(sink==1) {
            if(mu==0 && perm[nu][row]==col) z+=quarter(f,phase[nu][row]);
        } else {
            int mid=perm[mu][row];
            if(perm[nu][mid]==col) z+=quarter(f,phase[mu][row]+phase[nu][mid]);
        }
    }
    if(sink==2 && col>=2) z=-z;
    return z;
}

std::array<Quaternion,6> field_strength(const Lattice& l,int x) {
    std::array<Quaternion,6> leaves; int i=0;
    for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu) leaves[i++]=l.clover(x,mu,nu);
    return leaves;
}

#include "projected_planes.hpp"
#include "temporal_columns.hpp"
#include "link_update.hpp"

void mass_curve(const Lattice& l,int degree,double tol,int limit,double spatial_lower) {
    if(degree<1 || degree>32 || spatial_lower<=ward_cert::up(1.0/2592))
        throw std::runtime_error("Mass curve needs a spatial gap on the whole cap and degree 1..32");
    Wilson d(l,0);
    ward_cert::Certificate cert(0,spatial_lower);
    for(int col=0;col<4;++col) {
        Field rhs(l.volume),previous;
        #pragma omp parallel for schedule(static)
        for(int site=0;site<l.volume;site+=l.side) {
            auto leaves=field_strength(l,site);
            for(int i=0;i<12;++i)
                rhs[site][i]=curvature_entry(i/3,col,i%3,0,leaves)/double(l.volume/l.side);
        }
        for(int j=0;j<=degree;++j) {
            Field x(l.volume);
            solve(d,rhs,x,tol,limit);
            cert.mass_term(l,col,j,x,j==0 ? nullptr : &previous);
            if(j==0 && std::getenv("WARD_CURVE_SINK_NORMS")) {
                auto bounds=cert.sink_norms(l,col);
                std::cout<<"mass_sink "<<col<<std::hexfloat;
                for(double x:bounds) std::cout<<" "<<x;
                std::cout<<std::defaultfloat<<std::endl;
            }
            if(j<degree) {
                previous.swap(x);
                #pragma omp parallel for schedule(static)
                for(int site=0;site<l.volume;++site) for(int i=0;i<12;++i)
                    rhs[site][i]=-previous[site][i]/2592.0;
            }
        }
    }
}

void measure(const Lattice& l,double m,double tol,int limit,int spatial_site,double spatial_lower=0,
             std::optional<ward_cert::Interval> mass_window=std::nullopt) {
    Wilson d(l,m);
    std::optional<LinkResponse> link,second;
    std::optional<TemporalColumns> columns;
    if(const char* which=std::getenv("WARD_TEMPORAL_COLUMN")) {
        if(std::getenv("WARD_BOND_PAIR") || !std::getenv("WARD_BOND_CERT") ||
           !std::getenv("WARD_BOND_SINK_CERT"))
            throw std::runtime_error("Column scan requires both certificates and one active bond");
        columns.emplace(l,spatial_site,std::stoi(which));
        int site=columns->sites[columns->column];
        link.emplace(l,site/l.side,site%l.side);
    } else if(std::getenv("WARD_BOND_RESPONSE")) link.emplace(l,spatial_site,l.side-2);
    if(std::getenv("WARD_BOND_PAIR")) {
        if(!link) throw std::runtime_error("Paired bonds require WARD_BOND_RESPONSE");
        second.emplace(l,spatial_site,l.side-4);
    }
    ward_cert::Certificate certificate;
    bool certify=(l.side>=4 || std::getenv("WARD_PLANE_GRAM")) && !std::getenv("WARD_SKIP_CERT") &&
        (m==1.0/2592 || (m==-1.0/2592 && spatial_lower>ward_cert::up(1.0/2592)));
    if(mass_window) {
        certificate=ward_cert::Certificate(*mass_window,spatial_lower);
        certify=true;
    } else if(certify && spatial_lower>0)
        certificate=ward_cert::Certificate(m>0 ? 1 : -1,spatial_lower);
    double volume3=double(l.side)*l.side*l.side;
    std::array<std::array<C,2>,3> traces{};
    std::array<double,3> error_factors{};
    std::optional<ProjectedPlanes> planes;
    if (const char* readout=std::getenv("WARD_PLANE_GRAM"))
        planes.emplace(l.side,std::string(readout)=="all");
    for(int col=0;col<4;++col) {
        Field b(l.volume),x(l.volume);
        #pragma omp parallel for schedule(static)
        for(int site=0;site<l.volume;site+=l.side) {
            auto leaves=field_strength(l,site);
            for(int s=0;s<4;++s) for(int c=0;c<3;++c)
                b[site][3*s+c]=curvature_entry(s,col,c,0,leaves)/volume3;
        }
        Solve info=solve(d,b,x,tol,limit);
        if(certify) certificate.add_column(l,col,x);
        if(link) link->add_source(x,col);
        if(second) second->add_source(x,col);
        for(int channel=0;channel<3;++channel) {
            double re=0,im=0,square=0;
            #pragma omp parallel for reduction(+:re,im,square) schedule(static)
            for(int space=0;space<l.volume/l.side;++space) {
                for(int shift=(channel? -1:0);shift<=(channel?1:0);shift+=2) {
                    int site=space*l.side+l.side/3+shift;
                    double weight=channel?0.5*shift:1;
                    auto leaves=field_strength(l,site);
                    for(int s=0;s<4;++s) for(int c=0;c<3;++c) {
                        C row=weight*curvature_entry(col,s,c,channel,leaves);
                        C term=-row*x[site][3*s+c];
                        re+=term.real(); im+=term.imag(); square+=std::norm(row);
                    }
                }
            }
            C contribution(re,im);
            traces[channel][0]+=contribution;
            traces[channel][1]+=(col<2 ? contribution : -contribution);
            error_factors[channel]+=std::sqrt(square)*info.residual;
        }
        if (planes) planes->add(d,col,x,info,b,tol,limit,certify ? &certificate : nullptr);
        std::cout<<"solve "<<m<<" "<<col<<" "<<info.iterations<<" "<<info.residual<<" "<<info.source_norm<<std::endl;
    }
    if (planes) planes->print(m,certify);
    if(certify) certificate.print(std::cout);
    if(std::getenv("WARD_BOND_CERT") && (!link || !certify))
        throw std::runtime_error("Bond column certificates require endpoint and bond response");
    if(link) {
        auto* cert=std::getenv("WARD_BOND_CERT") ? &certificate : nullptr;
        if(second) std::cout<<"bond_index 0\n";
        link->complete(d,tol,limit,cert,second ? &*second : nullptr,columns ? &*columns : nullptr);
        if(columns) columns->print();
        if(second) {
            std::cout<<"bond_index 1\n";
            second->complete(d,tol,limit,cert,&*link);
        }
    }
    for(int c=0;c<3;++c) {
        for(C trace:traces[c]) if(!std::isfinite(trace.real()) || !std::isfinite(trace.imag()))
            throw std::runtime_error("Nonfinite trace");
        std::cout<<"row "<<m<<" "<<c<<" "<<traces[c][0].real()<<" "<<traces[c][1].real()<<" "
                 <<traces[c][0].imag()<<" "<<traces[c][1].imag()<<" "<<error_factors[c]<<std::endl;
    }
}
} // namespace

int main(int argc,char** argv) {
    if(argc!=8 && argc!=9) {
        std::cerr<<"side seed hot sweep_list mass_list tolerance max_iterations [write_links]\n"; return 2;
    }
    int n=std::stoi(argv[1]),hot=std::stoi(argv[3]),limit=std::stoi(argv[7]);
    double tol=std::stod(argv[6]);
    if(n<3 || n>48 || (hot!=0 && hot!=1) || !(tol>0 && tol<1) || limit<1) return 2;
    std::vector<int> checkpoints;
    std::vector<double> masses;
    std::string item;
    std::istringstream steps(argv[4]),parameters(argv[5]);
    while(std::getline(steps,item,',')) {
        int stop=std::stoi(item);
        if(stop<0 || (!checkpoints.empty() && stop<=checkpoints.back())) return 2;
        checkpoints.push_back(stop);
    }
    while(std::getline(parameters,item,',')) {
        double m=std::stod(item);
        if(!std::isfinite(m)) return 2;
        masses.push_back(m);
    }
    if(masses.empty() || checkpoints.empty() || (argc==9 && checkpoints.size()!=1)) return 2;
    int selected_origin=0;
    const char* origin_text=std::getenv("WARD_TIME_ORIGIN");
    const bool all_origins=origin_text && std::string(origin_text)=="all";
    if(origin_text && checkpoints.size()!=1) return 2;
    if(origin_text && !all_origins) {
        std::size_t consumed=0;
        selected_origin=std::stoi(origin_text,&consumed);
        if(origin_text[consumed]!='\0' || selected_origin<0 || selected_origin>=n) return 2;
    }
    uint64_t seed=std::stoull(argv[2]);
    double beta=4*std::log(double(n));
    Lattice grid(n,seed,hot);
    int sweep=0;
    const int observations=all_origins ? n : static_cast<int>(checkpoints.size());
    for(int observation=0;observation<observations;++observation) {
        const int stop=all_origins ? checkpoints.front() : checkpoints[observation];
        const int origin=all_origins ? observation : selected_origin;
        for(;sweep<stop;++sweep) grid.sweep(beta);
        if(origin) {
            const int delta=all_origins ? 1 : origin;
            // A translated periodic gauge field with the original fermion seam.
            #pragma omp parallel for schedule(static)
            for(int x=0;x<grid.volume;x+=n) {
                auto base=grid.link.begin()+x;
                std::rotate(base,base+delta,base+n);
            }
        }
        if(argc==9 && (!all_origins || origin==0)) {
            std::ofstream f(argv[8],std::ios::binary);
            f.write(reinterpret_cast<const char*>(grid.link.data()),grid.link.size()*sizeof(grid.link[0]));
            if(!f) throw std::runtime_error("Gauge export failed");
        }
        // A certified mass interval may contain an irrational running test mass.
        // The solve uses the supplied mass. The interval residual checks every mass.
        if(const char* bounds=std::getenv("WARD_MASS_INTERVAL")) {
            const char* cover=std::getenv("WARD_COVER_SIDE");
            std::istringstream in(bounds);
            std::string lo,hi;
            if(!cover || !std::getline(in,lo,',') || !std::getline(in,hi) ||
               masses.size()!=1 || std::getenv("WARD_SKIP_CERT"))
                throw std::runtime_error("Expected one mass, two endpoints and a cover side");
            std::size_t usedlo=0,usedhi=0;
            ward_cert::Interval interval(std::stod(lo,&usedlo),std::stod(hi,&usedhi));
            if(usedlo!=lo.size() || usedhi!=hi.size() ||
               !(interval.lo<=masses.front() && masses.front()<=interval.hi))
                throw std::runtime_error("Solve mass outside certificate interval");
            double floor=ward_neumann::diagonal_floor(grid,std::stoi(cover));
            std::cout<<"running_field "<<n<<" "<<seed<<" "<<hot<<" "<<sweep<<" "<<origin
                     <<" "<<std::hexfloat<<interval.lo<<" "<<interval.hi<<" "<<floor
                     <<std::defaultfloat<<std::endl;
            measure(grid,masses.front(),tol,limit,int(seed % (grid.volume/grid.side)),floor,interval);
            continue;
        }
        double spatial_lower=0;
        if(const char* side=std::getenv("WARD_COVER_SIDE"))
            spatial_lower=ward_neumann::diagonal_floor(grid,std::stoi(side));
        else if(std::getenv("WARD_SPATIAL_GAP"))
            spatial_lower=ward_cert::spatial_gap(grid);
        if(std::getenv("WARD_DUAL_NORMS")) {
            if(masses.size()!=1 || masses[0]!=0 || spatial_lower<=ward_cert::up(1.0/2592))
                throw std::runtime_error("Dual certificate requires zero expansion mass and a full-cap spatial gap");
            Wilson d(grid,0);
            ward_cert::Certificate cert(0,spatial_lower);
            std::cout<<"dual "<<n<<" "<<seed<<" "<<hot<<" "<<sweep<<" "<<origin<<" "
                     <<std::hexfloat<<spatial_lower<<std::defaultfloat<<std::endl;
            for(int ch=0;ch<3;++ch) for(int spin=0;spin<4;++spin) {
                auto rhs=cert.dual_source(grid,ch,spin);
                Field x(grid.volume);
                solve(d,rhs,x,tol,limit);
                auto bounds=cert.dual_bounds(grid,ch,spin,x);
                std::cout<<"dual_norm "<<ch<<" "<<spin<<" "<<std::hexfloat<<bounds[0]<<" "<<bounds[1]
                         <<std::defaultfloat<<std::endl;
            }
            continue;
        }
        if(const char* degree=std::getenv("WARD_MASS_DEGREE")) {
            if(masses.size()!=1 || masses[0]!=0) throw std::runtime_error("Mass curve expansion node must be zero");
            std::cout<<std::setprecision(17)<<"curve "<<n<<" "<<seed<<" "<<hot<<" "<<sweep<<" "
                     <<origin<<" "<<std::hexfloat<<spatial_lower<<std::defaultfloat<<std::endl;
            mass_curve(grid,std::stoi(degree),tol,limit,spatial_lower);
            continue;
        }
        for(double m:masses) {
            std::cout<<std::setprecision(17)<<"field "<<n<<" "<<seed<<" "<<hot<<" "<<sweep<<" "<<m<<" "<<beta<<std::endl;
            if(origin_text) std::cout<<"time_origin "<<origin<<std::endl;
            if(std::getenv("WARD_SPATIAL_GAP"))
                std::cout<<"spatial_gap "<<std::hexfloat<<spatial_lower<<std::defaultfloat<<std::endl;
            if(const char* steps=std::getenv("WARD_SEA_STEPS")) {
                const char* probes=std::getenv("WARD_SEA_PROBES");
                const char* noise=std::getenv("WARD_SEA_SEED");
                int count=probes ? std::stoi(probes) : 1, degree=std::stoi(steps);
                if(count<1 || count>4096 || degree<2 || degree>4096)
                    throw std::runtime_error("Invalid sea quadrature size");
                sea_trace(Wilson(grid,m),noise ? std::stoull(noise) : seed,count,degree);
            } else {
                measure(grid,m,tol,limit,int(seed % (grid.volume/grid.side)),spatial_lower);
            }
        }
    }
    return 0;
}
