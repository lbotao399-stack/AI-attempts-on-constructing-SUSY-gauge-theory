// Lanczos on the positive Hermitian squared Wilson operator, for the full vacuum log modulus.
void sea_trace(const Wilson& d, std::uint64_t seed, int probes, int steps) {
    const auto n=d.grid.volume;
    const double dimension=12.0*n;
    const double scale=1/std::sqrt(dimension);
    Field previous(n),q(n),action(n),scratch(n);
    for(int probe=0;probe<probes;++probe) {
        std::mt19937_64 noise(seed+0x9e3779b97f4a7c15ULL*probe);
        const C units[4]={{scale,0},{-scale,0},{0,scale},{0,-scale}};
        for(auto& site:q) for(auto& v:site) v=units[noise()&3];
        std::fill(previous.begin(),previous.end(),Spinor{});
        double last=0,imag=0;
        std::vector<double> diagonal,off;
        for(int j=0;j<steps;++j) {
            d.apply(q,scratch);
            // gamma_5 interchanges the upper and lower halves with a common minus.
            // The two common signs cancel in D^dagger D.
            #pragma omp parallel for schedule(static)
            for(int i=0;i<n;++i) for(int k=0;k<6;++k) std::swap(scratch[i][k],scratch[i][k+6]);
            d.apply(scratch,action);
            #pragma omp parallel for schedule(static)
            for(int i=0;i<n;++i) for(int k=0;k<6;++k) std::swap(action[i][k],action[i][k+6]);
            C dot=inner(q,action);
            imag=std::max(imag,std::abs(dot.imag()));
            double alpha=dot.real();diagonal.push_back(alpha);
            #pragma omp parallel for schedule(static)
            for(int i=0;i<n;++i) for(int k=0;k<12;++k)
                action[i][k]-=alpha*q[i][k]+last*previous[i][k];
            double beta=norm(action);
            if(!std::isfinite(alpha) || !std::isfinite(beta) || !(alpha>0))
                throw std::runtime_error("Invalid full-sea recurrence");
            if(beta<1e-13 || j+1==steps) break;
            last=beta;off.push_back(beta);
            previous.swap(q);q.swap(action);
            #pragma omp parallel for schedule(static)
            for(int i=0;i<n;++i) for(auto& value:q[i]) value/=beta;
        }
        std::cout<<"sea "<<(seed+0x9e3779b97f4a7c15ULL*probe)<<" "<<imag<<" "<<diagonal.size();
        for(double x:diagonal) std::cout<<" "<<x;
        for(double x:off) std::cout<<" "<<x;
        std::cout<<std::endl;
    }
}
