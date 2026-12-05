#include <mpfr.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>

// Compile with -std=c++17 -O2 -ffp-contract=off, IEC 60559 binary64.
struct Interval { double lo, hi; };
Interval c(double x) { return {x,x}; }
double dn(double x) { return std::nextafter(x,-std::numeric_limits<double>::infinity()); }
double up(double x) { return std::nextafter(x,std::numeric_limits<double>::infinity()); }
Interval add(Interval x,Interval y) {return {dn(x.lo+y.lo),up(x.hi+y.hi)};}
Interval neg(Interval x){return {-x.hi,-x.lo};}
Interval sub(Interval x,Interval y){return add(x,neg(y));}
Interval mul(Interval x,Interval y) {
    std::array<double,4> v{x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi};
    return {dn(*std::min_element(v.begin(),v.end())),up(*std::max_element(v.begin(),v.end()))};
}
Interval divi(Interval x,Interval y) {
    assert(y.lo>0);
    return mul(x,{dn(1/y.hi),up(1/y.lo)});
}
double directed_fn(double x,int(*f)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t),mpfr_rnd_t d) {
    mpfr_t v;
    mpfr_init2(v,100);
    mpfr_set_d(v,x,MPFR_RNDN);
    f(v,v,d);
    double result=mpfr_get_d(v,d);
    mpfr_clear(v);
    return result;
}
Interval mono(Interval x,int(*f)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t)) {
    return {directed_fn(x.lo,f,MPFR_RNDD),directed_fn(x.hi,f,MPFR_RNDU)};
}
Interval sine(Interval x){return mono(x,mpfr_sin);}
using Word=std::uint64_t;
using Wide=unsigned __int128;
Interval wide_bounds(Wide lower,Wide upper) {
    return {dn(static_cast<double>(lower)),up(static_cast<double>(upper))};
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559);
    constexpr int n=1<<17, m=1<<9, scale=1<<24;
    // From the independent directed energy moment computation donor334-2mom.cpp.
    Interval A{0x1.0668c4d34dc8ep+1,0x1.0676cb09d4b6ep+1};
    Interval t=mul(c(2),mono(divi(c(1),c(480)),mpfr_asin));
    Interval t_half=mul(c(.5),t);
    std::vector<Interval> p(n+1),bump(n+1);
    for(int i=0;i<=n;i++){
        const double u=double(i)/n;
        p[i]=divi(sine(mul(t,c(u))),t);
        if(i==n) { bump[i]=c(0); continue; }
        Interval h=mul(c(230400),mul(sine(mul(t_half,c(1-u))),sine(mul(t_half,c(1+u)))));
        bump[i]=mono(neg(divi(c(1),h)),mpfr_exp);
    }
    std::vector<Word> lower(n),upper(n),sum_lower(n+1),sum_upper(n+1);
    Wide norm_lower=0,norm_upper=0;
    for(int i=0;i<n;i++){
        Interval y=mul({p[i].lo,p[i+1].hi},{bump[i+1].lo,bump[i].hi});
        lower[i]=static_cast<Word>(std::floor(std::max(0.,y.lo)*scale));
        upper[i]=static_cast<Word>(std::ceil(y.hi*scale));
        assert(upper[i]<=scale);
        sum_lower[i+1]=sum_lower[i]+lower[i]; sum_upper[i+1]=sum_upper[i]+upper[i];
        norm_lower+=Wide(lower[i])*lower[i]; norm_upper+=Wide(upper[i])*upper[i];
    }
    Interval norm=wide_bounds(norm_lower,norm_upper);
    double min_weight=1, min_r=1, max_r=-1; int max_node=-1;
    for(int j=m/16;j<=m;j++){
        const int k=j*(n/m);
        Wide num_low=0,num_high=0;
        for(int i=0;i<n;i++){
            int left_min=std::min(std::abs(i-k),std::abs(i+1-k));
            int left_max=std::max(std::abs(i-k),std::abs(i+1-k));
            int right_min=std::min(n,i+k);
            int right_max=std::min(n,i+1+k);
            if(right_min>left_max) num_low+=Wide(lower[i])*(sum_lower[right_min]-sum_lower[left_max]);
            num_high+=Wide(upper[i])*(sum_upper[right_max]-sum_upper[left_min]);
        }
        Interval z=c(double(j)/m),tz=mul(t,z),sinz=sine(tz);
        Interval weight=divi(mul(t,wide_bounds(num_low,num_high)),mul(mul(c(2.*n),sinz),norm));
        Interval chord=divi(mul(c(2),sine(mul(c(.5),tz))),t);
        Interval r=add(mono(weight,mpfr_log),mul(A,mul(chord,chord)));
        min_weight=std::min(min_weight,weight.lo);min_r=std::min(min_r,r.lo);
        if(r.hi>max_r){max_r=r.hi;max_node=j;}
    }
    std::printf("N=%d m=%d min_W=%a min_R=%a max_R=%a node=%d\n",n,m,min_weight,min_r,max_r,max_node);
    std::printf("bounds %.14g <= W; %.14g <= node_R <= %.14g\n",min_weight,min_r,max_r);
    // |W'|<=sqrt(2A)<3, nearest grid point at most 1/(2m) away.
    assert(min_weight>.14 && .14-3./(2*m)>.125);
    // |R''| <= 2A (8+64+1) < 302, interpolation error at most 302/(8 m^2).
    assert(sub(c(min_r),c(302./(8*m*m))).lo>-.18999);
    assert(add(c(max_r),c(302./(8*m*m))).hi<.18999);
}
