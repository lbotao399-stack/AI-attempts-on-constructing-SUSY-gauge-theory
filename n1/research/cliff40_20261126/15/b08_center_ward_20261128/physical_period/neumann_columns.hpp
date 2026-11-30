#pragma once
// Requires the Wilson lattice and the outward-rounded rotation arithmetic.
namespace ward_neumann {
using ward_cert::Interval;
using ward_cert::up;
using ward_cert::down;
struct Box {
    int length,dim,width;
    std::vector<Interval> entries;
    std::vector<double> factor;
    Box(int size):length(size),dim(3*size*size*size),width(3*size*size+3),
        entries(dim*width),factor(dim*width) {}
    int slot(int i,int j) const { return i*width+i-j; }

    void load(const Lattice& grid,int root) {
        std::fill(entries.begin(),entries.end(),Interval{});
        for(int z=0;z<length;++z) for(int y=0;y<length;++y) for(int x=0;x<length;++x) {
            int local=x+length*(y+length*z);
            int n=grid.side,space=root/n;
            int site=root%n+n*((space%n+x)%n+n*((space/n%n+y)%n+n*((space/(n*n)+z)%n)));
            int coord[]={x,y,z};
            for(int axis=0,stride=1;axis<3;++axis,stride*=length) {
                if(coord[axis]+1>=length) continue;
                int next=local+stride;
                const auto& link=grid.link[site][1+axis];
                if(!ward_cert::valid(link)) throw std::runtime_error("Invalid spatial quaternion");
                auto rot=ward_cert::rotation(ward_cert::unit(link));
                for(int i=0;i<3;++i) {
                    // Each incident internal edge contributes exactly one half.
                    for(int vertex:{local,next}) {
                        Interval& diag=entries[slot(3*vertex+i,3*vertex+i)];
                        diag=Interval(diag.lo+0.5);
                    }
                    for(int j=0;j<3;++j)
                        entries[slot(3*next+j,3*local+i)]=-ward_cert::scale(rot[3*i+j],0.5);
                }
            }
        }
    }

    // Propose a Cholesky factor of K-shift I. Only the subsequent residual is trusted.
    bool propose(double shift) {
        for(int i=0;i<dim;++i) {
            int first=std::max(0,i-width+1);
            for(int j=first;j<=i;++j) {
                auto a=entries[slot(i,j)];
                double v=(a.lo+a.hi)*0.5-(i==j ? shift : 0.0);
                for(int k=first;k<j;++k) v-=factor[slot(i,k)]*factor[slot(j,k)];
                if(i==j) {
                    if(!(v>0)) return false;
                    factor[slot(i,i)]=std::sqrt(v);
                } else factor[slot(i,j)]=v/factor[slot(j,j)];
            }
        }
        return true;
    }

    double certified(double shift) const {
        std::vector<double> residual(dim);
        for(int i=0;i<dim;++i) {
            int first=std::max(0,i-width+1);
            for(int j=first;j<=i;++j) {
                Interval r=entries[slot(i,j)];
                if(i==j) r=r-Interval(shift);
                for(int k=first;k<=j;++k) {
                    double v=factor[slot(i,k)]*factor[slot(j,k)];
                    r={down(r.lo-up(v)),up(r.hi-down(v))};
                }
                double e=ward_cert::max_abs(r);
                if(!std::isfinite(e)) throw std::runtime_error("Nonfinite residual");
                residual[i]=up(residual[i]+e);
                if(i!=j) residual[j]=up(residual[j]+e);
            }
        }
        return down(shift-*std::max_element(residual.begin(),residual.end()));
    }
};
// Keep all temporal bonds in one spatial column. The floating iteration only
// proposes a positive test vector. The lower bound itself uses integers.
constexpr std::int64_t potential_scale=1LL<<20;
int temporal_floor(const std::vector<double>& floors,int offset,int n,
                   std::vector<int>& potential,std::vector<int>& witness,int spatial_num,int spatial_den) {
    std::vector<double> weight(n,1.0),next(n);
    for(int t=0;t<n;++t) {
        int dyadic=static_cast<int>(floors[offset+t]*potential_scale);
        potential[t]=dyadic*spatial_num/spatial_den;
    }
    for(int it=0;it<384;++it) {
        for(int t=0;t<n;++t) {
            double v=potential[t]/double(potential_scale);
            next[t]=(0.5-0.5*v)*weight[t]+0.25*(weight[(t+n-1)%n]+weight[(t+1)%n]);
        }
        if(it%32==31) {
            double peak=*std::max_element(next.begin(),next.end());
            for(double& v:next) v/=peak;
        }
        next.swap(weight);
    }
    for(int t=0;t<n;++t) witness[t]=std::max(1,int(weight[t]*(1<<27)));
    int lower=potential_scale;
    for(int t=0;t<n;++t) {
        std::int64_t numerator=potential_scale*(witness[(t+n-1)%n]+witness[(t+1)%n]);
        std::int64_t denominator=2LL*witness[t];
        std::int64_t row=potential_scale+potential[t]-(numerator+denominator-1)/denominator;
        lower=static_cast<int>(std::max<std::int64_t>(0,std::min<std::int64_t>(lower,row)));
    }
    return std::max(lower,*std::min_element(potential.begin(),potential.end()));
}

void spatial_floors(const Lattice& grid,int n,int length,int step,int blocks,int offset,bool dense,
                    std::vector<double>& floors,std::vector<int>& chosen) {
    const int count=static_cast<int>(floors.size());
    #pragma omp parallel
    {
        if(!ward_cert::environment_ok()) std::terminate();
        Box box(length);
        #pragma omp for schedule(static)
        for(int index=0;index<count;++index) {
            int t=index%n,b=index/n;
            int x=(b%blocks)*step+offset,y=(b/blocks%blocks)*step+offset,z=(b/(blocks*blocks))*step+offset;
            box.load(grid,t+n*(x+n*(y+n*z)));
            // The dyadic trial values are in units of 1/1024.
            int options[]={0,2,4,6,8,12,16,24,32,48,64,96,128,192,256};
            int finer[]={0,2,4,6,8,12,16,20,24,28,32,36,40,44,48,52,56,64,80,96,128,192,256};
            const int* trials=dense ? finer : options;
            int lo=0,hi=dense ? sizeof(finer)/sizeof(*finer) : sizeof(options)/sizeof(*options);
            while(hi-lo>1) {
                int mid=(hi+lo)/2;
                if(box.propose(trials[mid]/1024.0)) lo=mid;
                else hi=mid;
            }
            chosen[index]=trials[lo];
            double shift=chosen[index]/1024.0;
            floors[index]=shift && box.propose(shift) ? std::max(0.0,box.certified(shift)) : 0.0;
        }
    }
}

// Disjoint tubes in each diagonal tiling cover every temporal bond, while
// each spatial bond appears in exactly side-1 of the side offsets.
double diagonal_floor(const Lattice& grid,int side) {
    const int n=grid.side;
    if(side<2 || side>6 || n%side) throw std::runtime_error("Incompatible cover side");
    const int blocks=n/side, columns=blocks*blocks*blocks;
    std::vector<double> floors(n*columns);
    std::vector<int> proposals(n*columns);
    int sum=0;
    for(int offset=0;offset<side;++offset) {
        spatial_floors(grid,n,side,side,blocks,offset,true,floors,proposals);
        int least=1<<20;
        #pragma omp parallel reduction(min:least)
        {
            std::vector<int> potential(n),witness(n);
            #pragma omp for schedule(static)
            for(int col=0;col<columns;++col)
                least=std::min(least,temporal_floor(floors,col*n,n,potential,witness,side,side-1));
        }
        sum+=least;
    }
    return std::max(0.0,down(double(sum)/(side*double(potential_scale))));
}
} // namespace ward_neumann
