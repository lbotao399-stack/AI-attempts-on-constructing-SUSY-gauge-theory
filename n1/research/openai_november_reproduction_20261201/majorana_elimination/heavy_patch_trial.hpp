    // The trial has zero boundary halo. The patch row norm is the global norm of its zero extension.
    std::pair<double,double> heavy_trial_bound(const Lattice& l,const Field& trial) {
        bare_mass=Interval(-0.5);
        setup(l);
        check_iterate(trial);
        std::vector<double> upper(l.volume),lower(l.volume);
        int invalid=0;
        #pragma omp parallel reduction(|:invalid)
        {
            if(!environment_ok())invalid=1;
            #pragma omp for schedule(static)
            for(int site=0;site<l.volume;++site) {
                double nu=0,de=0;
                auto values=stencil(l,site,trial);
                for(int i=0;i<12;++i){
                    nu=up(nu+norm_squared_upper(values[i]));
                    double x=trial[site][i].real(),y=trial[site][i].imag();
                    de=down(de+down(x*x));de=down(de+down(y*y));
                }
                upper[site]=nu;
                lower[site]=de;
            }
        }
        double nu=0,de=0;
        for(size_t site=0;site<upper.size();++site){
            nu=up(nu+upper[site]);de=down(de+lower[site]);
        }
        if(invalid || !std::isfinite(nu) || !(de>0)) throw std::runtime_error("invalid Rayleigh interval");
        return {nu,de};
    }
