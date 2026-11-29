#include "wilson_lattice.hpp"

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
