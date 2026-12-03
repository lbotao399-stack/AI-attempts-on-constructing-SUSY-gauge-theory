// Compile in the archived Ward solver tree. The input box includes its one-hop halo.
#define main original_ward_driver
#include "physical_period/ward.cpp"
#undef main
#include <cstdint>
#include <cstring>
#include <random>

extern "C" void dstev_(const char*,const int*,double*,double*,double*,const int*,double*,int*);

static void load_box(Lattice& grid, const std::string& file) {
    std::ifstream input(file,std::ios::binary);
    if (!input) throw std::runtime_error("missing archive box");
    for (int site=0;site<grid.volume;++site) for(auto& link:grid.link[site]) {
        double q[4]; input.read(reinterpret_cast<char*>(q),sizeof q);
        double n=std::sqrt(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
        if(!input || !(std::abs(n-1)<1e-9)) throw std::runtime_error("bad unit link");
        link={q[0],-q[1],q[2],-q[3]};
    }
    if(input.peek()!=std::char_traits<char>::eof())throw std::runtime_error("box length");
}

static void chirality(Field& v) {
    // Overall sign cancels in gamma_5 D gamma_5.
    #pragma omp parallel for schedule(static)
    for(size_t i=0;i<v.size();++i) for(int j=0;j<6;++j) std::swap(v[i][j],v[i][j+6]);
}

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    int ell=std::stoi(argv[2]),steps=std::stoi(argv[3]),seed=std::stoi(argv[4]);
    if(ell<2 || ell>12 || steps<8 || steps>400) return 2;
    int side=2*ell+1;
    Lattice grid(side,1,false);load_box(grid,argv[1]);
    const double c=std::cos(std::acos(-1.)/(2*ell));
    const int physical=std::stoi(argv[5]);
    if(physical!=0 && physical!=1) return 2;
    Wilson d(grid,physical ? -0.5 : 3.5*c-4);
    std::vector<int> halo;
    for(int i=0;i<grid.volume;++i){
        int x=i;bool outside=false;
        for(int mu=0;mu<4;++mu){const int k=x%side;x/=side;outside|=(k==0 || k==side-1);}
        if(outside)halo.push_back(i);
    }
    auto restrict_input=[&](Field& x) {
        #pragma omp parallel for schedule(static)
        for(size_t j=0;j<halo.size();++j)x[halo[j]]=Spinor{};
    };
    Field q(grid.volume),last(grid.volume),work(grid.volume),tmp(grid.volume);
    std::mt19937_64 gen(seed);std::normal_distribution<double> normal;
    for(auto& s:q) for(auto& z:s)z=C(normal(gen),normal(gen));
    restrict_input(q);
    double n=norm(q);
    for(auto& s:q)for(auto& z:s)z/=n;
    const Field initial=q;
    std::vector<double> a(steps),b(steps);
    auto apply_square=[&](){
        d.apply(q,tmp);chirality(tmp);d.apply(tmp,work);chirality(work);restrict_input(work);
    };
    auto advance=[&](int j){
        const double prev=j?b[j-1]:0;
        #pragma omp parallel for schedule(static)
        for(int i=0;i<grid.volume;++i)for(int k=0;k<12;++k)work[i][k]-=a[j]*q[i][k]+prev*last[i][k];
    };
    for(int j=0;j<steps;++j){
        apply_square();a[j]=inner(q,work).real();advance(j);b[j]=norm(work);
        if(!(b[j]>0) || !std::isfinite(b[j]))return 3;
        last.swap(q);q.swap(work);
        #pragma omp parallel for schedule(static)
        for(int i=0;i<grid.volume;++i)for(auto& z:q[i])z/=b[j];
    }
    auto diag=a,off=b;
    std::vector<double> eigvec(steps*steps),scratch(2*steps);
    char want='V';int info=0;dstev_(&want,&steps,diag.data(),off.data(),eigvec.data(),&steps,scratch.data(),&info);
    if(info)throw std::runtime_error("LAPACK tridiagonal failure");
    q=initial;last.assign(grid.volume,{});Field trial(grid.volume);
    for(int j=0;j<steps;++j){
        #pragma omp parallel for schedule(static)
        for(int i=0;i<grid.volume;++i)for(int k=0;k<12;++k)trial[i][k]+=eigvec[j]*q[i][k];
        if(j+1==steps)break;
        apply_square();advance(j);last.swap(q);q.swap(work);
        #pragma omp parallel for schedule(static)
        for(int i=0;i<grid.volume;++i)for(auto& z:q[i])z/=b[j];
    }
    q=trial;restrict_input(q);
    n=norm(q);
    if(!(n>1e-12)) throw std::runtime_error("zero Ritz trial");
    for(auto& s:q)for(auto& z:s)z/=n;
    d.apply(q,tmp);
    double rq=inner(tmp,tmp).real();chirality(tmp);d.apply(tmp,work);chirality(work);restrict_input(work);
    difference(work,work,rq,q);
    double residual=norm(work);
    if(!std::isfinite(rq) || !std::isfinite(residual))return 4;
    ward_cert::Certificate certificate;
    const auto bound=certificate.heavy_trial_bound(grid,q);
    std::cout<<std::hexfloat<<bound.first<<' '<<bound.second<<' '<<std::defaultfloat;
    std::cout<<std::setprecision(17)<<rq<<' '<<residual<<' '<<diag[0]<<' '<<4*(1-c*c)<<'\n';
}
