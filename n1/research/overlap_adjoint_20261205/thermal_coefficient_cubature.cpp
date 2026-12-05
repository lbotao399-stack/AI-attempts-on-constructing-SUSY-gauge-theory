// Directed Darboux bounds for the thermal coefficient, one radial slice at a time.
// Compile with a C++17 compiler and -lmpfr -lgmp, without fast-math.
#include <mpfr.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

struct Interval { double lo, hi; };
constexpr double infinity = std::numeric_limits<double>::infinity();
double down(double x) { return std::nextafter(x, -infinity); }
double up(double x) { return std::nextafter(x, infinity); }
Interval point(double x) { return {x,x}; }
Interval add(Interval x, Interval y) { double lower=down(x.lo+y.lo); return {x.lo>=0 && y.lo>=0?std::max(0.,lower):lower,up(x.hi+y.hi)}; }
Interval sub(Interval x, Interval y) { return {down(x.lo-y.hi),up(x.hi-y.lo)}; }
Interval pos(Interval x) { return {std::max(0.,x.lo),std::max(0.,x.hi)}; }
Interval mul(Interval x, Interval y) {
    if(x.lo<0 || y.lo<0) throw std::domain_error("positive product");
    return pos({down(x.lo*y.lo),up(x.hi*y.hi)});
}
Interval divpos(Interval x, Interval y) {
    if(x.lo<0 || !(y.lo>0)) throw std::domain_error("positive quotient");
    return pos({down(x.lo/y.hi),up(x.hi/y.lo)});
}
Interval sq(Interval x) { return mul(x,x); }
using Function = int (*)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t);
double unary(double x, Function f, mpfr_rnd_t dir, bool divide_by_x=false) {
    mpfr_t value;
    mpfr_init2(value,80);
    mpfr_set_d(value,x,MPFR_RNDN);
    f(value,value,dir);
    if(divide_by_x) mpfr_div_d(value,value,x,dir);
    double out=mpfr_get_d(value,dir);
    mpfr_clear(value);
    return out;
}
Interval increasing(Interval x, Function f) {
    return {unary(x.lo,f,MPFR_RNDD),unary(x.hi,f,MPFR_RNDU)};
}
Interval cosine(Interval x) {
    return pos({unary(x.hi,mpfr_cos,MPFR_RNDD),unary(x.lo,mpfr_cos,MPFR_RNDU)});
}
Interval cardinal(Interval x, bool hyperbolic) {
    auto f=hyperbolic?mpfr_sinh:mpfr_sin;
    auto endpoint=[f](double t,mpfr_rnd_t dir) {return t==0 ? 1. : unary(t,f,dir,true);};
    return {endpoint(hyperbolic?x.lo:x.hi,MPFR_RNDD),endpoint(hyperbolic?x.hi:x.lo,MPFR_RNDU)};
}
Interval pi_interval() {
    mpfr_t v;
    mpfr_init2(v,80);
    mpfr_const_pi(v,MPFR_RNDD);
    double lo=mpfr_get_d(v,MPFR_RNDD);
    mpfr_const_pi(v,MPFR_RNDU);
    double hi=mpfr_get_d(v,MPFR_RNDU);
    mpfr_clear(v);
    return {lo,hi};
}

// For nonzero n tabulate sech(pi sqrt(x)) on a uniform squared-radius mesh.
struct Modes {
    int cutoff;
    static constexpr int scale=128;
    Interval pi=pi_interval(), center{0.,0.};
    std::vector<Interval> table;
    std::vector<std::array<int,3>> sites;
    explicit Modes(int k):cutoff(k) {
        int end=scale*3*(2*k+1)*(2*k+1)+3;
        table.reserve(end+1);
        for(int i=0;i<=end;++i) {
            auto radius=increasing(point(double(i)/scale),mpfr_sqrt);
            table.push_back(divpos(point(1.),increasing(mul(pi,radius),mpfr_cosh)));
        }
        for(int i=-k;i<=k;++i) for(int j=-k;j<=k;++j) for(int l=-k;l<=k;++l) {
            if(!i && !j && !l) continue;
            sites.push_back({i,j,l});
            center=add(center,mul(point(2.),increasing(table[4*scale*(i*i+j*j+l*l)],mpfr_atanh)));
        }
    }
    Interval log_nonzero(const std::array<Interval,3>& u, Interval c) const {
        // The input endpoints are dyadics for power-of-two subdivisions, so each
        // operation for coordinate distances, squared radii and mesh indices
        // below is exact up to the enforced maximum mesh size and cutoff.
        std::array<std::array<Interval,13>,3> dist{};
        for(int axis=0;axis<3;++axis) for(int n=-cutoff;n<=cutoff;++n) {
            double left=std::abs(2*n+u[axis].lo),right=std::abs(2*n+u[axis].hi);
            dist[axis][n+cutoff]={std::min(left*left,right*right),std::max(left*left,right*right)};
        }
        Interval linear{0.,0.}, cubic{0.,0.};
        for(auto n:sites) {
            auto a=dist[0][n[0]+cutoff], b=dist[1][n[1]+cutoff], d=dist[2][n[2]+cutoff];
            int low=int(std::floor(scale*(a.lo+b.lo+d.lo)));
            int high=int(std::ceil(scale*(a.hi+b.hi+d.hi)));
            Interval h{table.at(high).lo,table.at(low).hi};
            linear=add(linear,h);
            cubic=add(cubic,mul(h,sq(h)));
        }
        // 0 <= atanh(v)-v <= v^3/[3(1-v^2)], v<=sech(pi)<1/10.
        // Include the cubic lower term. The omitted fifth and higher terms
        // cost at most (1/100)/(1-1/100) times this cubic upper term.
        auto third=divpos(mul(mul(c,sq(c)),cubic),point(3.));
        auto upper=divpos(mul(point(100.),third),point(99.));
        return mul(point(2.),add(mul(c,linear),{third.lo,upper.hi}));
    }
    Interval squared_density(Interval logm,bool upper_corner) const {
        if(upper_corner) logm={-logm.hi,-logm.lo};
        int first=cutoff+1;
        double tail=std::ldexp(32.*(24*first*first+2),-4*(2*first-1));
        auto logarithm=add(sub(logm,center),{-tail,tail});
        return increasing(add(logarithm,logarithm),mpfr_exp);
    }
};

std::array<Interval,2> cell(const Modes& modes,Interval s,std::array<Interval,4> y) {
    auto pi=modes.pi;
    auto r2=pos(add(add(sq(y[0]),sq(y[1])),sq(y[2])));
    auto quarter=point(.25),half=point(.5);
    auto S=add(r2,mul(quarter,sq(y[3])));
    auto half_p=mul(mul(half,pi),mul(s,increasing(r2,mpfr_sqrt)));
    auto half_q=mul(mul(quarter,pi),mul(s,y[3]));
    auto H=add(mul(mul(sq(mul(half,pi)),r2),sq(cardinal(half_p,true))),
               mul(mul(sq(mul(quarter,pi)),sq(y[3])),sq(cardinal(half_q,false))));
    auto A=add(sq(pos(increasing(half_p,mpfr_sinh))),sq(cosine(half_q)));
    auto cosq=cosine(pos(add(half_q,half_q)));
    std::array<Interval,3> u;
    for(int i=0;i<3;++i) u[i]={s.lo*y[i].lo,s.hi*y[i].hi};
    auto logm=modes.log_nonzero(u,cosq);
    auto time=pos(sub(point(1.),mul(half,mul(s,y[3]))));
    auto radius2=add(sq(time),mul(sq(s),r2));
    auto low=divpos(mul(sq(A),pos(sub(y[3],mul(s,S)))),mul(sq(H),radius2));
    auto s5=mul(s,sq(sq(s)));
    auto high=divpos(mul(mul(s5,sq(H)),pos(sub(point(1.),mul(sq(s),S)))),mul(sq(A),S));
    return {mul(mul(point(2048.),modes.squared_density(logm,false)),low),
            mul(mul(point(2048.),modes.squared_density(logm,true)),high)};
}

int main(int argc,char** argv) {
    if(argc!=5 && argc!=7) {
        std::cerr<<"usage: thermal subdivisions cutoff radial_start radial_end [second_start second_end]\n";
        return 2;
    }
    int m=std::stoi(argv[1]),k=std::stoi(argv[2]),first=std::stoi(argv[3]),end=std::stoi(argv[4]);
    int second_first=argc==7?std::stoi(argv[5]):0;
    int second_end=argc==7?std::stoi(argv[6]):m;
    if(second_first<0||second_first>=second_end||second_end>m) return 2;
    if(m<1||m>1024||(m&(m-1))||k<1||k>6||first<0||first>=end||end>m) return 2;
    if(!std::numeric_limits<double>::is_iec559) return 2;
    Modes modes(k);
    auto tile=[m](int i)->Interval {return {double(i)/m,double(i+1)/m};};
    auto volume=point(std::ldexp(1.,-4*std::ilogb(double(m))));
    for(int i=first;i<end;++i) {
        Interval total{0.,0.};
        for(int j=second_first;j<second_end;++j) for(int l=0;l<m;++l) for(int h=0;h<m;++h) {
            for(int pivot:{0,3}) {
                auto y=pivot==0? std::array<Interval,4>{point(1.),tile(j),tile(l),tile(h)}
                               : std::array<Interval,4>{tile(j),tile(l),tile(h),point(1.)};
                auto both=cell(modes,tile(i),y);
                auto weighted=mul(point(pivot==0?3.:1.),pos(add(both[0],both[1])));
                total=pos(add(total,mul(volume,weighted)));
            }
        }
        // Hexadecimal binary64 bounds round-trip exactly in the reducer.
        std::cout<<m<<" "<<k<<" "<<i<<" "<<std::hexfloat<<total.lo<<" "<<total.hi;
        if(argc==7) std::cout<<" "<<second_first<<" "<<second_end;
        std::cout<<std::endl;
    }
}
