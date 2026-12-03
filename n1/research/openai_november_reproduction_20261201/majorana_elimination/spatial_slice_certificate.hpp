// The pinned HiRep reader supplies Lattice, interval Neumann boxes and site order.
void certify_spatial_slices(const Lattice& grid, int side) {
    const int n = grid.side;
    const int scale = 1<<20;
    if (side<2 || side>6 || n<side || n>96 || n%side) throw std::runtime_error("invalid spatial tiling");
    const int volume=n*n*n, blocks=n/side;
    std::vector<int> potentials(n*volume);
    std::vector<double> floors(n*blocks*blocks*blocks);
    std::vector<int> proposals(floors.size());
    for (int offset=0; offset<side; ++offset) {
        ward_neumann::spatial_floors(grid,n,side,side,blocks,offset,true,floors,proposals);
        for (int z=0; z<n; ++z) for (int y=0; y<n; ++y) for (int x=0; x<n; ++x) {
            const int i=x+n*(y+n*z);
            const int col=((x-offset+n)%n)/side+blocks*(((y-offset+n)%n)/side+
                           blocks*(((z-offset+n)%n)/side));
            for (int t=0;t<n;++t) {
                const double bound=floors[col*n+t];
                if (!(bound>=0 && bound<=1)) throw std::runtime_error("bad Neumann floor");
                potentials[t*volume+i]+=static_cast<int>(scale*bound);
            }
        }
    }
    std::vector<std::array<int,6>> neighbors(volume);
    for (int i=0;i<volume;++i) for (int axis=0,stride=1;axis<3;++axis,stride*=n) {
        const int k=i/stride%n;
        neighbors[i][2*axis]=i+(k+1==n?1-n:1)*stride;
        neighbors[i][2*axis+1]=i+(k==0?n-1:-1)*stride;
    }
    std::vector<int> result(n);
    #pragma omp parallel for schedule(static)
    for (int t=0;t<n;++t) {
        const int* raw=&potentials[t*volume];
        int best=0;
        for (int share:{2,4,6,7}) {
            // share/8 of the Neumann potential, the rest scalar kinetic energy.
            std::vector<double> w(volume,1.0),next(volume);
            for (int iter=0;iter<72;++iter) {
                for (int i=0;i<volume;++i) {
                    double adjacent=0;
                    for (int j:neighbors[i]) adjacent+=w[j];
                    double v=double(raw[i]/(side-1))/scale;
                    next[i]=w[i]*(1-(share*v+3*(8-share))/48)+(8-share)*adjacent/96;
                }
                w.swap(next);
            }
            std::vector<int> weights(volume);
            for (int i=0;i<volume;++i) {
                if (!(w[i]>0 && w[i]<=1.000001)) std::terminate();
                weights[i]=std::max(1,static_cast<int>((1<<24)*w[i]));
            }
            int lower=scale;
            for (int i=0;i<volume;++i) {
                std::int64_t a=0;
                for(int j:neighbors[i]) a+=weights[j];
                std::int64_t num=2LL*share*(raw[i]/(side-1))*weights[i]
                              +std::int64_t(8-share)*scale*(6LL*weights[i]-a);
                const std::int64_t den=16LL*weights[i];
                lower=std::min(lower,static_cast<int>(num/den-(num%den<0)));
            }
            best=std::max(best,lower);
        }
        result[t]=best;
    }
    std::cout<<"slice_floor "<<side<<" "<<scale;
    for (int value:result) std::cout<<" "<<value;
    std::cout<<std::endl;
}
