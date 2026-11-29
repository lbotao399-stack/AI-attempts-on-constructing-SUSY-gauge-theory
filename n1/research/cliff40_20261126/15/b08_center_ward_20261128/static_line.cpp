// Pure Wilson estimator for the two highest-mass coefficients B(u), E(u).
// Compile with g++ -O3 -std=c++17 -fopenmp static_line.cpp -o static_line.
#include <array>
#include <cmath>
#include <chrono>
#include <cstdlib>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#else
int omp_get_thread_num() { return 0; }
int omp_get_max_threads() { return 1; }
#endif

struct Quaternion {
    double w, x, y, z;
    Quaternion conjugate() const { return {w, -x, -y, -z}; }
    Quaternion operator+(Quaternion b) const { return {w+b.w,x+b.x,y+b.y,z+b.z}; }
    Quaternion operator*(double s) const { return {w*s,x*s,y*s,z*s}; }
    Quaternion operator*(Quaternion b) const {
        return {w*b.w-x*b.x-y*b.y-z*b.z, w*b.x+x*b.w+y*b.z-z*b.y,
                w*b.y+y*b.w+z*b.x-x*b.z, w*b.z+z*b.w+x*b.y-y*b.x};
    }
    double squared() const { return w*w+x*x+y*y+z*z; }
};
constexpr Quaternion identity{1,0,0,0};
double color_pair(Quaternion p, Quaternion q) { return p.x*q.x+p.y*q.y+p.z*q.z; }

struct Random {
    std::mt19937_64 engine;
    std::normal_distribution<double> normal;
    std::gamma_distribution<double> gamma{1.5,1.0};
    explicit Random(uint64_t seed) : engine(seed) {}
    double uniform() { return std::generate_canonical<double,53>(engine); }
    Quaternion tilted(double z) {
        if (z<1) {
            for (;;) {
                Quaternion q{normal(engine),normal(engine),normal(engine),normal(engine)};
                q=q*(1/std::sqrt(q.squared()));
                if (uniform()<std::exp(z*(q.w-1))) return q;
            }
        }
        for (;;) {
            double a=gamma(engine)/z, v=uniform();
            if (a>=2 || v*v>=1-a/2) continue;
            Quaternion direction{0,normal(engine),normal(engine),normal(engine)};
            direction=direction*std::sqrt(a*(2-a)/direction.squared());
            direction.w=1-a;
            return direction;
        }
    }
};

// I_3(z)/I_1(z), evaluated by backward recurrence for adjacent ratios.
// All physical runs here have 0 <= z <= 6*4*log(48).
double adjoint_mean(double z) {
    if (z==0) return 0;
    double ratio=0;
    for (int nu=180; nu>=2; --nu) ratio=z/(2*(nu+1)+z*ratio);
    return ratio*z/(4+z*ratio);
}

struct Lattice {
    int side, volume;
    std::vector<std::array<int,8>> neighbor;
    std::vector<std::array<Quaternion,4>> link;
    std::array<std::vector<int>,2> parity;
    std::vector<Random> random;
    Lattice(int n, uint64_t seed, bool hot) : side(n),volume(n*n*n*n),neighbor(volume),link(volume) {
        for (int thread=0;thread<omp_get_max_threads();++thread)
            random.emplace_back(seed+0x9e3779b97f4a7c15ULL*(thread+1));
        for (int x=0;x<volume;++x) {
            int stride=1, sum=0;
            for (int mu=0;mu<4;++mu) {
                int i=(x/stride)%n;
                sum+=i;
                neighbor[x][2*mu]=x+(i==n-1 ? 1-n : 1)*stride;
                neighbor[x][2*mu+1]=x+(i==0 ? n-1 : -1)*stride;
                stride*=n;
            }
            parity[sum%2].push_back(x);
        }
        #pragma omp parallel for schedule(static)
        for (int x=0;x<volume;++x) for (auto &u:link[x])
            u=hot ? random[omp_get_thread_num()].tilted(0) : identity;
    }
    Quaternion staple(int x,int mu) const {
        Quaternion sum{};
        int ahead=neighbor[x][2*mu];
        for(int nu=0;nu<4;++nu) if(nu!=mu) {
            int below=neighbor[x][2*nu+1];
            sum=sum+link[x][nu]*link[neighbor[x][2*nu]][mu]*link[ahead][nu].conjugate();
            sum=sum+link[below][nu].conjugate()*link[below][mu]*link[neighbor[below][2*mu]][nu];
        }
        return sum;
    }
    void sweep(double beta) {
        for(int mu=0;mu<4;++mu) for(const auto &sites:parity) {
            #pragma omp parallel for schedule(static)
            for(size_t i=0;i<sites.size();++i) {
                int x=sites[i];
                Quaternion b=staple(x,mu);
                double r=std::sqrt(b.squared());
                auto dq=random[omp_get_thread_num()].tilted(beta*r);
                link[x][mu]=r>0 ? dq*(b*(1/r)) : dq;
            }
        }
    }
    Quaternion clover(int x,int mu,int nu) const {
        const int steps[]={2*mu,2*nu,2*mu+1,2*nu+1};
        Quaternion sum{};
        for(int i=0;i<4;++i) {
            Quaternion q=identity;
            int site=x;
            for(int j=0;j<4;++j) {
                int d=steps[(i+j)%4], next=neighbor[site][d];
                q=q*((d%2) ? link[next][d/2].conjugate() : link[site][d/2]);
                site=next;
            }
            sum=sum+q;
        }
        sum.w=0;
        return sum*0.5;
    }
    std::array<double,5> observe(int x,int u,double beta) const {
        Quaternion raw=identity,magnetic=identity,electric=identity;
        double mag_weight=1,el_weight=1;
        int y=x;
        for(int k=0;k<u;++k) {
            Quaternion b=staple(y,0);
            double r=std::sqrt(b.squared()), a=adjoint_mean(beta*r);
            Quaternion mean_direction=r>0 ? b*(1/r) : identity;
            raw=raw*link[y][0];
            magnetic=magnetic*mean_direction;
            mag_weight*=a;
            if(k==0 || k==u-1) electric=electric*link[y][0];
            else {electric=electric*mean_direction; el_weight*=a;}
            y=neighbor[y][0];
        }
        std::array<double,5> out{};
        for(int mu=0;mu<4;++mu) for(int nu=mu+1;nu<4;++nu) {
            auto f=clover(x,mu,nu), g=clover(y,mu,nu);
            bool e=mu==0;
            auto q=e ? electric : magnetic;
            out[e?1:0]+=color_pair(f,raw*g*raw.conjugate());
            out[e?3:2]+=(e?el_weight:mag_weight)*color_pair(f,q*g*q.conjugate());
            int xm=neighbor[x][2*mu], xn=neighbor[x][2*nu];
            auto p=link[x][mu]*link[xm][nu]*link[xn][mu].conjugate()*link[x][nu].conjugate();
            out[4]+=(1-p.w)/6;
        }
        return out;
    }
};

int main(int argc,char**argv) {
    if(argc!=7) { std::cerr<<"side seed hot steps stride origins\n"; return 2; }
    int n=std::stoi(argv[1]),steps=std::stoi(argv[4]),stride=std::stoi(argv[5]),count=std::stoi(argv[6]);
    if((n!=6 && n!=12 && n!=36 && n!=48) || steps<0 || stride<1 || count<1) return 2;
    uint64_t seed=std::stoull(argv[2]);
    int hot=std::stoi(argv[3]);
    if(hot!=0 && hot!=1) return 2;
    double beta=4*std::log(double(n));
    using Clock=std::chrono::steady_clock;
    const auto started=Clock::now();
    const char* budget=std::getenv("B08_RUN_SECONDS");
    const double seconds=budget ? std::stod(budget) : 1.0e12;
    double previous_sweep=0;
    Lattice lattice(n,seed,hot);
    std::mt19937_64 locations(seed^0x243f6a8885a308d3ULL);
    std::uniform_int_distribution<int> draw(0,lattice.volume-1);
    std::cout<<std::setprecision(17);
    for(int step=0;step<=steps;++step) {
        auto tick=Clock::now();
        if(step && std::chrono::duration<double>(tick-started).count()+2*previous_sweep+2>=seconds) break;
        if(step) {
            lattice.sweep(beta);
            previous_sweep=std::chrono::duration<double>(Clock::now()-tick).count();
        }
        if(step%stride) continue;
        // Reuse the same origins for both separations, keeping raw and conditional data paired.
        std::vector<int> sample(count);
        for(auto &x:sample) x=draw(locations);
        for(int u=n/3-1;u<=n/3;++u) {
            if(u<2) continue;
            std::vector<std::array<double,5>> obs(count);
            #pragma omp parallel for schedule(static)
            for(int i=0;i<count;++i) obs[i]=lattice.observe(sample[i],u,beta);
            std::array<double,5> sum{};
            for(const auto &r:obs) for(int j=0;j<5;++j) sum[j]+=r[j];
            std::cout<<n<<' '<<seed<<' '<<hot<<' '<<step<<' '<<u<<' '<<count;
            for(double v:sum) {
                if(!std::isfinite(v)) throw std::runtime_error("Nonfinite gauge observable");
                std::cout<<' '<<v/count;
            }
            std::cout<<std::endl;
        }
    }
    return 0;
}
