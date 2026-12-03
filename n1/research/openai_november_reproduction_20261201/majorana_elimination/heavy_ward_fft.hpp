// Included just after struct Solve in the pinned physical_period/ward.cpp.
// fftw3.h must be included before that file (outside its anonymous namespace).
Solve solve(const Wilson& d, const Field& b, Field& x, double tol, int limit) {
    const int n=d.grid.side;
    if (d.mass!=-0.5) throw std::runtime_error("heavy free inverse requires mass -1/2");
    const double pi=std::acos(-1.);
    const double source_norm=norm(b);
    Field residual(b.size()), correction(b.size());
    static_assert(sizeof(Spinor)==12*sizeof(fftw_complex));
    const int shape[]={n,n,n,n}; // FFTW row-major order: z, y, x, time.
    auto* buffer=reinterpret_cast<fftw_complex*>(correction.data());
    if (!fftw_init_threads()) throw std::runtime_error("FFTW threads unavailable");
    fftw_plan_with_nthreads(omp_get_max_threads());
    fftw_plan forward=fftw_plan_many_dft(4,shape,12,buffer,nullptr,12,1,buffer,nullptr,12,1,
                                         FFTW_FORWARD,FFTW_ESTIMATE);
    fftw_plan backward=fftw_plan_many_dft(4,shape,12,buffer,nullptr,12,1,buffer,nullptr,12,1,
                                          FFTW_BACKWARD,FFTW_ESTIMATE);
    if (!forward || !backward) throw std::runtime_error("FFTW plan failed");
    std::vector<C> twist(n);
    std::vector<std::array<double,4>> table(n);
    for (int j=0;j<n;++j) {
        twist[j]=std::polar(1.,-pi*j/n);
        const double space=2*pi*j/n,time=pi*(2*j+1)/n;
        table[j]={std::sin(time),1-std::cos(time),std::sin(space),1-std::cos(space)};
    }
    int iterations=0;
    double residual_norm=0;
    for (;;) {
        d.apply(x,residual);
        difference(residual,b,1.,residual);
        residual_norm=norm(residual);
        if (residual_norm<=tol*source_norm || iterations==limit) break;
        #pragma omp parallel for schedule(static)
        for (int site=0;site<d.grid.volume;++site)
            for (int i=0;i<12;++i) correction[site][i]=twist[site%n]*residual[site][i];
        fftw_execute(forward);
        #pragma omp parallel for schedule(static)
        for (int site=0;site<d.grid.volume;++site) {
            double diagonal=d.mass,squared=0;
            std::array<double,4> sine;
            int j=site;
            for (int mu=0;mu<4;++mu,j/=n) {
                const auto& v=table[j%n];
                sine[mu]=v[mu==0 ? 0 : 2];
                diagonal+=v[mu==0 ? 1 : 3];
                squared+=sine[mu]*sine[mu];
            }
            const auto in=correction[site];
            const double divisor=(diagonal*diagonal+squared)*d.grid.volume;
            for (int spin=0;spin<4;++spin) for (int color=0;color<3;++color) {
                C value=diagonal*in[3*spin+color];
                for (int mu=0;mu<4;++mu)
                    value+=sine[mu]*quarter(in[3*perm[mu][spin]+color],phase[mu][spin]+3);
                correction[site][3*spin+color]=value/divisor;
            }
        }
        fftw_execute(backward);
        #pragma omp parallel for schedule(static)
        for (int site=0;site<d.grid.volume;++site)
            for (int i=0;i<12;++i) x[site][i]+=std::conj(twist[site%n])*correction[site][i];
        ++iterations;
    }
    fftw_destroy_plan(forward);
    fftw_destroy_plan(backward);
    if (!(residual_norm<=tol*source_norm)) throw std::runtime_error("heavy inverse residual failed");
    return {iterations,residual_norm,source_norm};
}
