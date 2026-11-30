#pragma once
// Independent interval postpass for the exact endpoint masses. Include after Lattice and Field.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <vector>

#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "The Wilson interval postpass requires strict IEEE arithmetic."
#endif

namespace ward_cert {

static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8 &&
              std::numeric_limits<double>::digits==53 && FLT_EVAL_METHOD==0,
              "The interval postpass requires IEEE binary64 expression evaluation.");

// Every operation starts with a finite bounded operand; infinities cannot occur on admitted inputs.
inline double up(double value) {
    if (value==0) return std::numeric_limits<double>::denorm_min();
    std::uint64_t bits;
    std::memcpy(&bits,&value,sizeof(bits));
    bits += value>0 ? std::uint64_t(1) : std::uint64_t(-1);
    std::memcpy(&value,&bits,sizeof(value));
    return value;
}
inline double down(double value) { return -up(-value); }

inline bool environment_ok() {
    volatile double smallest=std::numeric_limits<double>::min();
    volatile double half=0.5;
    volatile double small=smallest*half;
    volatile double recovered=small+small;
    return small>0 && recovered==smallest && std::fegetround()==FE_TONEAREST &&
           up(1.0)==1.0+0x1p-52 && down(-1.0)==-1.0-0x1p-52;
}

struct Interval {
    double lo=0, hi=0;
    Interval()=default;
    explicit Interval(double exact):lo(exact),hi(exact) {}
    Interval(double low,double high):lo(low),hi(high) {}
};

inline Interval operator+(Interval x,Interval y) { return {down(x.lo+y.lo),up(x.hi+y.hi)}; }
inline Interval operator-(Interval x) { return {-x.hi,-x.lo}; }
inline Interval operator-(Interval x,Interval y) { return x+(-y); }
inline Interval operator*(Interval x,Interval y) {
    double a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
    return {down(std::min(std::min(a,b),std::min(c,d))),up(std::max(std::max(a,b),std::max(c,d)))};
}
inline Interval scale(Interval x,double positive) {
    return {down(x.lo*positive),up(x.hi*positive)};
}
inline Interval divide(Interval x,double positive) {
    return {down(x.lo/positive),up(x.hi/positive)};
}
inline double max_abs(Interval x) { return std::max(-x.lo,x.hi); }
inline double square_upper(Interval x) { double a=max_abs(x); return up(a*a); }

struct Complex { Interval re,im; };
inline Complex operator+(Complex x,Complex y) { return {x.re+y.re,x.im+y.im}; }
inline Complex operator-(Complex x) { return {-x.re,-x.im}; }
inline Complex operator-(Complex x,Complex y) { return x+(-y); }
inline Complex operator*(Interval x,Complex y) { return {x*y.re,x*y.im}; }
inline Complex half(Complex x) { return {scale(x.re,0.5),scale(x.im,0.5)}; }
inline Complex phase_times(Complex x,int phase) {
    switch (phase%4) {
    case 0: return x;
    case 1: return {-x.im,x.re};
    case 2: return -x;
    default:return {x.im,-x.re};
    }
}
inline double norm_squared_upper(Complex x) { return up(square_upper(x.re)+square_upper(x.im)); }

using Quat=std::array<Interval,4>;
using Rotation=std::array<Interval,9>;
using Planes=std::array<std::array<Interval,3>,6>;
constexpr int columns[4][4]={{0,1,2,3},{3,2,1,0},{3,2,1,0},{2,3,0,1}};
constexpr int phases[4][4]={{0,0,2,2},{1,1,3,3},{0,2,2,0},{1,3,3,1}};

inline bool valid(Quaternion q) {
    const double a[]={q.w,q.x,q.y,q.z};
    double largest=0;
    for (double t:a) {
        if (!(std::abs(t)<=2)) return false;
        largest=std::max(largest,std::abs(t));
    }
    return largest>=0.25;
}

inline Quat unit(Quaternion q) {
    double a[]={q.w,q.x,q.y,q.z};
    Interval sum;
    for (double t:a) sum=sum+Interval(t)*Interval(t);
    Interval inv(down(1/up(std::sqrt(sum.hi))),up(1/down(std::sqrt(sum.lo))));
    return {Interval(q.w)*inv,Interval(q.x)*inv,Interval(q.y)*inv,Interval(q.z)*inv};
}

inline Quat product(const Quat& a,const Quat& b) {
    return {a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
            a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3],
            a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]};
}

inline Rotation rotation(const Quat& q) {
    Rotation r;
    const Interval diag=scale(q[0]*q[0],2)-Interval(1);
    for (int i=0;i<3;++i) {
        int j=(i+1)%3,k=(i+2)%3;
        r[3*i+i]=diag+scale(q[i+1]*q[i+1],2);
        auto symmetric=scale(q[i+1]*q[j+1],2);
        auto skew=scale(q[0]*q[k+1],2);
        r[3*i+j]=symmetric-skew;
        r[3*j+i]=symmetric+skew;
    }
    return r;
}

inline Planes curvature(const Lattice& l,int site) {
    Planes f{}; int plane=0;
    for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu,++plane) {
        int steps[]={2*mu,2*nu,2*mu+1,2*nu+1};
        for(int start=0;start<4;++start) {
            int x=site;
            Quat p{Interval(1),Interval(0),Interval(0),Interval(0)};
            for(int k=0;k<4;++k) {
                int d=steps[(start+k)%4],y=l.neighbor[x][d];
                Quat q=unit(l.link[(d%2)?y:x][d/2]);
                if(d%2) for(int j=1;j<4;++j) q[j]=-q[j];
                p=product(p,q); x=y;
            }
            for(int j=0;j<3;++j) f[plane][j]=f[plane][j]+scale(p[j+1],0.5);
        }
    }
    return f;
}

inline Complex entry(const Planes& f,int sink,int row,int col,int color,int group=-1) {
    Complex z{}; int plane=0;
    for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu,++plane) {
        if (group>=0 && group!=(mu==0 ? 0 : 1)) continue;
        const Complex coef{f[plane][color],Interval(0)};
        if(sink==1) {
            if(mu==0 && columns[nu][row]==col) z=z+phase_times(coef,phases[nu][row]);
        } else {
            int mid=columns[mu][row];
            if(columns[nu][mid]==col) z=z+phase_times(coef,phases[mu][row]+phases[nu][mid]);
        }
    }
    return (sink==2 && col>=2) ? -z : z;
}

class Certificate {
    std::vector<std::array<Rotation,4>> rotations;
    std::vector<std::array<Planes,4>> slices;
    std::array<std::array<Interval,2>,3> traces{};
    std::array<double,4> residuals{};
    const Lattice* grid=nullptr;
    int next_column=0;
    Interval bare_mass=divide(Interval(1),2592);
    double inverse_bound=2592;
    struct Partial {
        double residual_squared=0;
        std::array<double,3> row_squared{};
        std::array<Interval,3> trace{};
    };

    void setup(const Lattice& l) {
        if (l.side<3 || l.side>48 || l.volume!=l.side*l.side*l.side*l.side)
            throw std::runtime_error("Unsupported certificate lattice");
        int invalid=0;
        rotations.resize(l.volume);
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int x=0;x<l.volume;++x) for(int mu=0;mu<4;++mu) {
                if(!ok || !valid(l.link[x][mu])) { invalid=1; continue; }
                rotations[x][mu]=rotation(unit(l.link[x][mu]));
            }
        }
        if(invalid) throw std::runtime_error("Invalid link or floating-point environment");
        slices.resize(l.volume/l.side);
        int t=l.side/3;
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int s=0;s<l.volume/l.side;++s) if(ok) {
                int x=s*l.side;
                slices[s]={curvature(l,x),curvature(l,x+t),curvature(l,x+t-1),curvature(l,x+t+1)};
            }
        }
        if(invalid) throw std::runtime_error("Invalid clover floating-point environment");
        grid=&l;
    }

    std::array<Complex,12> stencil(const Lattice& l,int x,const Field& iterate) const {
        const auto& psi=iterate[x];
        int time=x%l.side;
        std::array<Complex,12> dx;
        const Interval diagonal=Interval(4)+bare_mass;
        for(int j=0;j<12;++j) dx[j]=diagonal*Complex{Interval(psi[j].real()),Interval(psi[j].imag())};
        for(int dir=0;dir<8;++dir) {
            int mu=dir/2,back=dir%2,y=l.neighbor[x][dir];
            bool seam=mu==0 && (back ? time==0 : time==l.side-1);
            const auto& r=rotations[back?y:x][mu];
            for(int s=0;s<4;++s) {
                if(mu==0 && (back ? s>=2 : s<2)) continue;
                Complex projected[3];
                for(int c=0;c<3;++c) {
                    auto raw=iterate[y][3*s+c];
                    projected[c]={Interval(raw.real()),Interval(raw.imag())};
                    if(mu) {
                        raw=iterate[y][3*columns[mu][s]+c];
                        Complex other{Interval(raw.real()),Interval(raw.imag())};
                        projected[c]=half(projected[c]+phase_times(other,phases[mu][s]+(back?0:2)));
                    }
                }
                for(int i=0;i<3;++i) {
                    Complex rotated{};
                    for(int j=0;j<3;++j) rotated=rotated+r[back?3*j+i:3*i+j]*projected[j];
                    dx[3*s+i]=seam ? dx[3*s+i]+rotated : dx[3*s+i]-rotated;
                }
            }
        }
        return dx;
    }

    void visit(const Lattice& l,int x,int col,const Field& iterate,Partial& a) const {
        const auto& psi=iterate[x];
        int time=x%l.side,space=x/l.side,t=l.side/3,volume3=l.volume/l.side;
        auto dx=stencil(l,x,iterate);
        for(int s=0;s<4;++s) for(int c=0;c<3;++c) {
            Complex rhs{};
            if(time==0) {
                rhs=entry(slices[space][0],0,s,col,c);
                rhs={divide(rhs.re,volume3),divide(rhs.im,volume3)};
            }
            a.residual_squared=up(a.residual_squared+norm_squared_upper(rhs-dx[3*s+c]));
        }
        for(int channel=0;channel<3;++channel) {
            if(channel==0 ? time!=t : (time!=t-1 && time!=t+1)) continue;
            int slice=channel==0 ? 1 : (time==t-1 ? 2 : 3);
            for(int s=0;s<4;++s) for(int c=0;c<3;++c) {
                Complex row=entry(slices[space][slice],channel,col,s,c);
                if(channel) row=half(time<t ? -row : row);
                const auto v=psi[3*s+c];
                a.row_squared[channel]=up(a.row_squared[channel]+norm_squared_upper(row));
                a.trace[channel]=a.trace[channel]-(row.re*Interval(v.real())-row.im*Interval(v.imag()));
            }
        }
    }

    // D^dagger = J D J, where J interchanges the two spinor halves.
    // Return the component of J L^dagger for the signed physical sink L.
    Complex dual_component(int side,int site,int channel,int spin,int component) const {
        int shift=site%side-side/3;
        if((channel==0 && shift!=0) || (channel!=0 && std::abs(shift)!=1)) return {};
        int slice=(channel==0 ? 1 : (shift<0 ? 2 : 3));
        auto row=entry(slices[site/side][slice],channel,spin,(component/3+2)%4,component%3);
        if(channel) row=half(shift<0 ? -row : row);
        return {-row.re,row.im};
    }

    static void check_iterate(const Field& x) {
        // Bound inputs before interval products; all finite intermediate bounds lie far below overflow.
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            if(!environment_ok()) invalid=1;
            #pragma omp for schedule(static)
            for(std::size_t i=0;i<x.size();++i) for(auto z:x[i])
                if(!(std::abs(z.real())<=0x1p60 && std::abs(z.imag())<=0x1p60)) invalid=1;
        }
        if(invalid) throw std::runtime_error("Invalid iterate or floating-point environment");
    }

public:
    Certificate()=default;
    Certificate(Interval mass,double spatial_lower):bare_mass(mass) {
        if(!(mass.lo<=mass.hi && mass.lo>=-1 && mass.hi<=1 && spatial_lower>=0 && spatial_lower<=1))
            throw std::runtime_error("Invalid endpoint gap");
        Interval lower=Interval(spatial_lower)+mass;
        if(!(lower.lo>0)) throw std::runtime_error("Endpoint coercivity unproved");
        inverse_bound=up(1/lower.lo);
        if(!std::isfinite(inverse_bound)) throw std::runtime_error("Unbounded inverse enclosure");
    }
    Certificate(int sign,double spatial_lower):
        Certificate(sign==0 ? Interval(0) : divide(Interval(sign),2592),spatial_lower) {
        if(sign < -1 || sign > 1) throw std::runtime_error("Invalid endpoint sign");
    }
    void add_column(const Lattice& l,int col,const Field& x) {
        if(col!=next_column || col>=4 || x.size()!=static_cast<std::size_t>(l.volume) ||
           (grid && grid!=&l) || !environment_ok()) throw std::runtime_error("Invalid certificate input");
        if(!grid) setup(l);
        check_iterate(x);
        int invalid=0;
        constexpr int chunk=128;
        std::vector<Partial> blocks((l.volume+chunk-1)/chunk);
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(blocks.size());++k) if(ok) {
                Partial local;
                for(int i=k*chunk;i<std::min((k+1)*chunk,l.volume);++i) visit(l,i,col,x,local);
                blocks[k]=local;
            }
        }
        if(invalid) throw std::runtime_error("Invalid residual floating-point environment");
        Partial sum;
        for(const auto& block:blocks) {
            sum.residual_squared=up(sum.residual_squared+block.residual_squared);
            for(int i=0;i<3;++i) {
                sum.row_squared[i]=up(sum.row_squared[i]+block.row_squared[i]);
                sum.trace[i]=sum.trace[i]+block.trace[i];
            }
        }
        double residual=up(std::sqrt(sum.residual_squared));
        residuals[col]=residual;
        for(int i=0;i<3;++i) {
            double radius=up(up(inverse_bound*residual)*up(std::sqrt(sum.row_squared[i])));
            Interval bounded=sum.trace[i]+Interval(-radius,radius);
            traces[i][0]=traces[i][0]+bounded;
            traces[i][1]=traces[i][1]+(col<2 ? bounded : -bounded);
        }
        ++next_column;
    }

    using PlaneBounds=std::vector<std::array<std::array<Complex,2>,2>>;

    // Enclose each ordered contraction on the normalized-link field. add_column
    // has already certified the full-source vector on this grid and mass range.
    PlaneBounds projected_column(const Lattice& l,int col,const Field& full,const Field& electric,
                                 int first_shift=-1,int count=3) const {
        const int first_time=l.side/3+first_shift;
        if(first_time<0 || first_time>=l.side || count<1 || count>l.side-first_time)
            throw std::runtime_error("Invalid projected sink times");
        if (grid!=&l || col<0 || col>=4 || next_column!=col+1 ||
            full.size()!=static_cast<std::size_t>(l.volume) || electric.size()!=full.size() ||
            !environment_ok()) throw std::runtime_error("Invalid projected certificate input");
        check_iterate(electric);
        int invalid=0;
        constexpr int chunk=128;
        std::vector<double> partial((l.volume+chunk-1)/chunk);
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(partial.size());++k) if(ok) {
                double squared=0;
                for(int site=k*chunk; site<std::min((k+1)*chunk,l.volume); ++site) {
                    auto dx=stencil(l,site,electric);
                    for(int i=0;i<12;++i) {
                        Complex rhs{};
                        if(site%l.side==0) {
                            rhs=entry(slices[site/l.side][0],0,i/3,col,i%3,0);
                            rhs={divide(rhs.re,l.volume/l.side),divide(rhs.im,l.volume/l.side)};
                        }
                        squared=up(squared+norm_squared_upper(rhs-dx[i]));
                    }
                }
                partial[k]=squared;
            }
        }
        if(invalid) throw std::runtime_error("Invalid projected residual environment");
        double squared=0;
        for(double block:partial) squared=up(squared+block);
        const double electric_residual=up(std::sqrt(squared));
        const double errors[]={up(inverse_bound*electric_residual),
                               up(inverse_bound*up(electric_residual+residuals[col]))};
        PlaneBounds bounds(count);
        #pragma omp parallel for schedule(static) reduction(|:invalid)
        for(int lag=0;lag<count;++lag) {
            if(!environment_ok()) { invalid=1; continue; }
            const int time=first_time+lag;
            const int shift=first_shift+lag;
            const int cached=time==0 ? 0 : (shift==-1 ? 2 : (shift==0 ? 1 : (shift==1 ? 3 : -1)));
            std::array<double,2> row_squared{};
            for(int space=0;space<l.volume/l.side;++space) {
                int site=space*l.side+time;
                Planes extra;
                if(cached<0) extra=curvature(l,site);
                const auto& leaves=cached<0 ? extra : slices[space][cached];
                for(int sink=0;sink<2;++sink) for(int i=0;i<12;++i) {
                    auto row=entry(leaves,0,col,i/3,i%3,sink);
                    if(col<2) row=-row;
                    row_squared[sink]=up(row_squared[sink]+norm_squared_upper(row));
                    const auto x=full[site][i], e=electric[site][i];
                    const Complex ef{Interval(e.real()),Interval(e.imag())};
                    const Complex mf=Complex{Interval(x.real()),Interval(x.imag())}-ef;
                    for(int source=0;source<2;++source) {
                        const auto v=source==0 ? ef : mf;
                        Complex term{row.re*v.re-row.im*v.im,row.re*v.im+row.im*v.re};
                        auto& value=bounds[lag][sink][source];
                        value=value+term;
                    }
                }
            }
            for(int sink=0;sink<2;++sink) for(int source=0;source<2;++source) {
                double radius=up(up(std::sqrt(row_squared[sink]))*errors[source]);
                Interval slack(-radius,radius);
                auto& value=bounds[lag][sink][source];
                value=value+Complex{slack,slack};
            }
        }
        if(invalid) throw std::runtime_error("Invalid projected sink environment");
        return bounds;
    }

    // Compressing a point-source column cannot increase this full solution error.
    double unit_column_error(const Lattice& l,int site,int component,const Field& iterate) {
        if(site<0 || site>=l.volume || component<0 || component>=12 ||
           iterate.size()!=static_cast<std::size_t>(l.volume) || (grid && grid!=&l) ||
           !environment_ok()) throw std::runtime_error("Invalid bond-column certificate input");
        if(!grid) setup(l);
        check_iterate(iterate);
        constexpr int chunk=128;
        std::vector<double> bounds((l.volume+chunk-1)/chunk);
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(bounds.size());++k) if(ok) {
                double squared=0;
                for(int x=k*chunk;x<std::min((k+1)*chunk,l.volume);++x) {
                    auto dx=stencil(l,x,iterate);
                    for(int i=0;i<12;++i) {
                        if(x==site && i==component) dx[i].re=dx[i].re-Interval(1);
                        squared=up(squared+norm_squared_upper(dx[i]));
                    }
                }
                bounds[k]=squared;
            }
        }
        if(invalid) throw std::runtime_error("Invalid point-source interval environment");
        double squared=0;
        for(double term:bounds) squared=up(squared+term);
        return up(inverse_bound*up(std::sqrt(squared)));
    }

    // Complex interval entries of the three physical sinks applied to this dyadic iterate.
    std::array<Complex,12> sink_contractions(const Lattice& l,const Field& iterate) const {
        if(grid!=&l || iterate.size()!=static_cast<std::size_t>(l.volume) || !environment_ok())
            throw std::runtime_error("Invalid bond sink input");
        int t=l.side/3, spaces=l.volume/l.side;
        constexpr int chunk=128;
        std::vector<std::array<Complex,12>> blocks((spaces+chunk-1)/chunk);
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(blocks.size());++k) if(ok) {
                auto& total=blocks[k];
                for(int space=k*chunk;space<std::min((k+1)*chunk,spaces);++space)
                    for(int ch=0;ch<3;++ch) for(int shift=ch?-1:0;shift<=(ch?1:0);shift+=2) {
                        const auto& leaves=slices[space][ch==0 ? 1 : (shift<0 ? 2 : 3)];
                        const auto& site=iterate[space*l.side+t+shift];
                        for(int spin=0;spin<4;++spin) for(int s=0;s<4;++s) for(int c=0;c<3;++c) {
                            auto row=entry(leaves,ch,spin,s,c);
                            if(ch) row=half(shift<0 ? -row : row);
                            auto v=site[3*s+c];
                            Interval re(v.real()), im(v.imag());
                            Complex product{row.re*re-row.im*im,row.re*im+row.im*re};
                            total[4*ch+spin]=total[4*ch+spin]-product;
                        }
                    }
            }
        }
        if(invalid) throw std::runtime_error("Invalid bond sink interval environment");
        std::array<Complex,12> result{};
        for(const auto& block:blocks) for(int i=0;i<12;++i) result[i]=result[i]+block[i];
        return result;
    }

    std::array<double,12> sink_bounds(const Lattice& l,const Field& iterate) const {
        auto intervals=sink_contractions(l,iterate);
        std::array<double,12> result{};
        for(int i=0;i<12;++i) result[i]=up(std::sqrt(norm_squared_upper(intervals[i])));
        return result;
    }

    std::array<double,3> sink_norms(const Lattice& l,int spin) const {
        if(grid!=&l || spin<0 || spin>=4 || !environment_ok())
            throw std::runtime_error("Invalid sink norm input");
        std::array<double,3> squared{};
        for(const auto& site:slices) {
            for(int ch=0;ch<3;++ch) for(int leaf=(ch?2:1);leaf<=(ch?3:1);++leaf)
                for(int s=0;s<4;++s) for(int c=0;c<3;++c) {
                    auto row=entry(site[leaf],ch,spin,s,c);
                    if(ch) row=half(row);
                    squared[ch]=up(squared[ch]+norm_squared_upper(row));
                }
        }
        for(auto& value:squared) value=up(std::sqrt(value));
        return squared;
    }

    Field dual_source(const Lattice& l,int channel,int spin) {
        if(channel<0 || channel>=3 || spin<0 || spin>=4 || (grid && grid!=&l))
            throw std::runtime_error("Invalid dual source");
        if(!grid) setup(l);
        Field rhs(l.volume);
        #pragma omp parallel for schedule(static)
        for(int space=0;space<l.volume/l.side;++space)
            for(int shift=channel?-1:0;shift<=(channel?1:0);shift+=2) {
                int x=space*l.side+l.side/3+shift;
                for(int i=0;i<12;++i) {
                    auto z=dual_component(l.side,x,channel,spin,i);
                    rhs[x][i]={(z.re.lo+z.re.hi)*0.5,(z.im.lo+z.im.hi)*0.5};
                }
            }
        return rhs;
    }

    std::array<double,2> dual_bounds(const Lattice& l,int channel,int spin,const Field& iterate) {
        if(channel<0 || channel>=3 || spin<0 || spin>=4 || (grid && grid!=&l) ||
           iterate.size()!=static_cast<std::size_t>(l.volume) || !environment_ok())
            throw std::runtime_error("Invalid dual residual input");
        if(!grid) setup(l);
        check_iterate(iterate);
        constexpr int chunk=128;
        std::vector<std::array<double,2>> blocks((l.volume+chunk-1)/chunk);
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(blocks.size());++k) if(ok)
                for(int x=k*chunk;x<std::min((k+1)*chunk,l.volume);++x) {
                    auto dx=stencil(l,x,iterate);
                    for(int i=0;i<12;++i) {
                        auto rhs=dual_component(l.side,x,channel,spin,i);
                        auto z=iterate[x][i];
                        blocks[k][0]=up(blocks[k][0]+norm_squared_upper(rhs-dx[i]));
                        blocks[k][1]=up(blocks[k][1]+norm_squared_upper({Interval(z.real()),Interval(z.imag())}));
                    }
                }
        }
        if(invalid) throw std::runtime_error("Invalid dual residual environment");
        std::array<double,2> result{};
        for(auto block:blocks) for(int j=0;j<2;++j) result[j]=up(result[j]+block[j]);
        for(auto& v:result) v=up(std::sqrt(v));
        return result;
    }

    void mass_term(const Lattice& l,int col,int degree,const Field& iterate,const Field* previous) {
        if(bare_mass.lo!=0 || bare_mass.hi!=0 || col<0 || col>=4 || degree<0 || (degree==0)!=(previous==nullptr) ||
           (grid && grid!=&l) || iterate.size()!=static_cast<std::size_t>(l.volume) ||
           (previous && previous->size()!=iterate.size()) || !environment_ok())
            throw std::runtime_error("Invalid mass-polynomial term");
        if(!grid) setup(l);
        check_iterate(iterate);
        if(previous) check_iterate(*previous);
        constexpr int chunk=128;
        std::vector<std::array<double,2>> blocks((l.volume+chunk-1)/chunk);
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            bool ok=environment_ok();
            if(!ok) invalid=1;
            #pragma omp for schedule(static)
            for(int k=0;k<static_cast<int>(blocks.size());++k) if(ok) {
                for(int x=k*chunk;x<std::min((k+1)*chunk,l.volume);++x) {
                    auto dx=stencil(l,x,iterate);
                    for(int i=0;i<12;++i) {
                        Complex rhs{};
                        if(previous) {
                            auto z=(*previous)[x][i];
                            rhs={divide(Interval(-z.real()),2592),divide(Interval(-z.imag()),2592)};
                        } else if(x%l.side==0) {
                            rhs=entry(slices[x/l.side][0],0,i/3,col,i%3);
                            rhs={divide(rhs.re,l.volume/l.side),divide(rhs.im,l.volume/l.side)};
                        }
                        auto v=iterate[x][i];
                        blocks[k][0]=up(blocks[k][0]+norm_squared_upper(rhs-dx[i]));
                        blocks[k][1]=up(blocks[k][1]+norm_squared_upper({Interval(v.real()),Interval(v.imag())}));
                    }
                }
            }
        }
        if(invalid) throw std::runtime_error("Invalid polynomial residual environment");
        double residual=0,norm=0;
        for(auto block:blocks) {
            residual=up(residual+block[0]);
            norm=up(norm+block[1]);
        }
        auto trace=sink_contractions(l,iterate);
        std::cout<<"mass_term "<<col<<" "<<degree<<" "<<std::hexfloat<<up(std::sqrt(residual))
                 <<" "<<up(std::sqrt(norm));
        for(int j=0;j<3;++j) std::cout<<" "<<trace[4*j+col].re.lo<<" "<<trace[4*j+col].re.hi;
        std::cout<<std::defaultfloat<<std::endl;
    }

    void print(std::ostream& out) const {
        if(next_column!=4) throw std::runtime_error("Incomplete certificate");
        for(double bound:residuals)
            if(!(std::isfinite(bound) && bound>=0)) throw std::runtime_error("Invalid residual enclosure");
        for(const auto& row:traces) for(auto value:row)
            if(!(std::isfinite(value.lo) && value.lo<=value.hi && std::isfinite(value.hi)))
                throw std::runtime_error("Unbounded row enclosure");
        auto old=out.flags();
        out<<std::hexfloat;
        for(int col=0;col<4;++col) out<<"cert_residual "<<col<<" "<<residuals[col]<<"\n";
        for(int i=0;i<3;++i)
            out<<"cert_row "<<i<<" "<<traces[i][0].lo<<" "<<traces[i][0].hi<<" "
               <<traces[i][1].lo<<" "<<traces[i][1].hi<<"\n";
        out.flags(old);
        out.flush();
    }
};
} // namespace ward_cert
