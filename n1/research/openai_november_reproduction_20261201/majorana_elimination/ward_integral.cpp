// Enclose real Gauss nodes of the limiting Ward coefficient with binary64 intervals.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "Requires strict IEEE arithmetic"
#endif
static_assert(FLT_EVAL_METHOD==0 && std::numeric_limits<double>::is_iec559 && sizeof(double)==8);

double outward(double v, bool upper) {
    if (v==0) return upper?std::numeric_limits<double>::denorm_min():-std::numeric_limits<double>::denorm_min();
    std::uint64_t bits;
    std::memcpy(&bits,&v,sizeof bits);
    bits += (v>0)==upper ? 1 : std::uint64_t(-1);
    std::memcpy(&v,&bits,sizeof v);
    return v;
}

struct I {
    double lo,hi;
    I(double n=0):lo(n),hi(n) {}
    I(double a,double b):lo(a),hi(b) {}
};
I enclose(double a,double b) {return {outward(a,false),outward(b,true)};}
I operator+(I a,I b){return enclose(a.lo+b.lo,a.hi+b.hi);}
I operator-(I a,I b){return enclose(a.lo-b.hi,a.hi-b.lo);}
I operator*(I a,I b){
    if (a.lo>=0 && b.lo>=0) return enclose(a.lo*b.lo,a.hi*b.hi);
    double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
    return enclose(std::min({p,q,r,s}),std::max({p,q,r,s}));
}
I operator/(I a,I b){
    if (!(b.lo>0)) throw std::runtime_error("nonpositive denominator");
    return a*enclose(1/b.hi,1/b.lo);
}
I square(I a) {
    double x=a.lo*a.lo, y=a.hi*a.hi;
    return {a.lo<=0 && a.hi>=0 ? 0 : outward(std::min(x,y),false),outward(std::max(x,y),true)};
}
I root(I a) {return enclose(std::sqrt(std::max(0.,a.lo)),std::sqrt(a.hi));}
I powi(I a,int n) {
    I r=1;
    for (;n;n/=2) {if(n%2) r=r*a; a=square(a);}
    return r;
}
// Consecutive binary64 bounds on pi.
const I pi{0x1.921fb54442d18p+1,0x1.921fb54442d19p+1};
const I beta{768.94802667,768.94802669}, norm{3.48465334,3.48465335};
std::array<I,4096> table;

void init_table() {
    I h=I(1)/48, term=1, sum=1;
    for(int j=1;j<=12;++j) {term=term*h/I(j);sum=sum+term;}
    I reciprocal=I(1)/(sum+I(0,term.hi)*h);
    table[0]=1;
    for(size_t i=1;i<table.size();++i) table[i]=table[i-1]*reciprocal;
}

// For binary64 q, floor(16q)/48 plus r is q/3. On 0<=r<=1/48 the
// degree-five exponential Taylor error is <=(1/48)^6/720. Include the
// rounding of r and all eleven Horner operations in an absolute 2^-41.
I exponential_at(double q) {
    const int j=static_cast<int>(16*q);
    if(j<0 || j>=static_cast<int>(table.size())) throw std::runtime_error("exponential table range");
    const double r=(q-j/16.)/3;
    const double v=1+r*(-1+r*(.5+r*(-1./6+r*(1./24-r/120.))));
    return table[j]*enclose(v-0x1p-41,v+0x1p-41);
}
I third_winding(I q) {return {exponential_at(q.hi).lo,exponential_at(q.lo).hi};}

// Entire even power series for cosine/cosh (factor=0) or sinc/sinhc (factor=1).
I even_series(I x2,int factor,bool alternating) {
    I term=1, sum=1;
    for(int j=1;j<=23;++j) {
        term=(term*x2)/I((2*j+factor-1)*(2*j+factor));
        sum=(alternating && j%2) ? sum-term : sum+term;
    }
    if (!(x2.hi<49)) throw std::runtime_error("even series range");
    return sum+I(-term.hi,term.hi);
}
struct Component { I squared,fourth; };
Component component(I x) {I y=square(x);return {y,square(y)};}

struct Moments { I density, bracket; };
Moments noncentral(I t,const std::array<I,3>& a,int cutoff) {
    std::array<std::vector<Component>,3> axes;
    for(int axis=0;axis<3;++axis)
        for(int k=-cutoff;k<=cutoff;++k) axes[axis].push_back(component(a[axis]+I(2*k)*pi));
    I cosine=even_series(square(t),0,true);
    I density=1, bracket=0;
    for(int i=0;i<=2*cutoff;++i) for(int j=0;j<=2*cutoff;++j) {
        I q2xy=axes[0][i].squared+axes[1][j].squared;
        I q4xy=axes[0][i].fourth+axes[1][j].fourth;
        for(int k=0;k<=2*cutoff;++k) {
            if (i==cutoff && j==cutoff && k==cutoff) continue;
            I q2=q2xy+axes[2][k].squared, q=root(q2);
            I l=(square(q2)+q4xy+axes[2][k].fourth)*I(.125);
            I z=third_winding(q), z2=square(z), e=z2*z, e2=square(e), shift=I(2)*e*cosine;
            I plus=I(1)+e2+shift, minus=I(1)+e2-shift;
            density=density*square(plus/minus);
            I reading=I(2)*q*(z2+square(z2))*(I(1)-e2)/(plus*minus);
            bracket=bracket+(l-beta)*reading;
        }
    }
    return {density,bracket};
}

struct Bound { I density_factor,bracket_tail; };
Bound omitted(int cutoff) {
    int k=cutoff+1;
    if(k<6) throw std::runtime_error("requires momentum cutoff at least five");
    I ratio=I(k+1)/I(k);
    I logtail=I(6240)*square(I(k))/powi(400,k)/(I(1)-square(ratio)/400);
    I tail=I(26)*I(5)/4*powi(12,5)*I(9)*powi(k,7)/powi(50,k)/(I(1)-powi(ratio,7)/50);
    if (!(logtail.hi<.25)) throw std::runtime_error("large density tail");
    return {I(1)+I(-2.,2.)*logtail,{0,tail.hi}};
}
I integrand(I s,const std::array<I,4>& coords,int time,int cutoff,Bound tail,I central) {
    I t=coords[time],q2=0,q4=0;
    std::array<I,3> space;
    int count=0;
    for(int axis=0;axis<4;++axis) if (axis!=time) {
        space[count++]=coords[axis];
        auto v=component(coords[axis]);
        q2=q2+v.squared;q4=q4+v.fourth;
    }
    Moments other=noncentral(t,space,cutoff);
    I quarter_q=q2*I(.25), quarter_t=square(t)*I(.25);
    I radial=q2*square(even_series(quarter_q,1,false))*I(.5);
    I minus=radial+square(t)*square(even_series(quarter_t,1,true))*I(.5);
    I plus=radial+I(2)*square(even_series(quarter_t,0,true));
    I h=plus/minus;
    I cleared=I(2)*q2*even_series(q2/9,0,false)*even_series(q2,1,false)*h/square(minus);
    I l=(square(q2)+q4)*I(.125);
    I reading=square(h)*(other.bracket+tail.bracket_tail)+(l-beta)*cleared;
    return I(32)/pi*square(s)*s*I(2)/(I(3)*norm)*other.density*tail.density_factor/central*reading;
}

struct Node {I point,price;};
int main(int argc,char** argv) {
    if(argc!=6) return 2;
    const int order=std::stoi(argv[2]),cutoff=std::stoi(argv[3]),shard=std::stoi(argv[4]),shards=std::stoi(argv[5]);
    if(order<2 || cutoff>16 || shard<0 || shards<1 || shard>=shards) return 2;
    if(std::fegetround()!=FE_TONEAREST || std::numeric_limits<double>::denorm_min()*1.0==0) return 3;
    init_table();
    std::ifstream input(argv[1]);
    std::vector<Node> nodes;
    std::string a,b,c,d;
    while(input>>a>>b>>c>>d) nodes.push_back({{std::stod(a),std::stod(b)},{std::stod(c),std::stod(d)}});
    if(static_cast<int>(nodes.size())!=order) return 2;
    for(auto n:nodes) if(!(0<n.point.lo && n.point.lo<=n.point.hi && n.point.hi<1 && 0<n.price.lo && n.price.lo<=n.price.hi)) return 2;
    Bound tail=omitted(cutoff);
    I central=I(16)*noncentral(0,{0,0,0},cutoff).density*tail.density_factor;
    I sum=0;
    long long count=0;
    for(int r=0;r<order;++r) for(int i=0;i<order;++i) for(int j=i;j<order;++j) for(int k=j;k<order;++k) {
        long long index=(static_cast<long long>(r)*order*(order+1)*(order+2)/6
             + (static_cast<long long>(order)*(order+1)*(order+2)
              -static_cast<long long>(order-i)*(order-i+1)*(order-i+2))/6
             + (j-i)*(2*order-i-j+1)/2 + k-j);
        if(index%shards!=shard) continue;
        I s=pi*nodes[r].point;
        std::array<I,4> coords{s,s*nodes[i].point,s*nodes[j].point,s*nodes[k].point};
        I local=0;
        for(int time=0;time<4;++time) local=local+integrand(s,coords,time,cutoff,tail,central);
        int permutations=i==k ? 1 : ((i==j || j==k)?3:6);
        sum=sum+I(permutations)*nodes[r].price*nodes[i].price*nodes[j].price*nodes[k].price*local;
        count+=4;
    }
    if(!std::isfinite(sum.lo) || !std::isfinite(sum.hi) || sum.lo>sum.hi) return 3;
    std::cout<<shard<<" "<<shards<<" "<<count<<" "<<std::hexfloat<<sum.lo<<" "<<sum.hi<<std::endl;
}
