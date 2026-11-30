// Verify the oriented spatial half-Laplacian on a partition into finite Neumann boxes.
#include "../wilson_lattice.hpp"
#include <algorithm>
#include <complex>
#include <sstream>
#include <string>
using C=std::complex<double>;
using Spinor=std::array<C,12>;
using Field=std::vector<Spinor>;
#include "certify.hpp"

namespace {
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
            int site=root+grid.side*(x+grid.side*(y+grid.side*z));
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
}

int main(int argc,char** argv) {
    if(argc!=6 && argc!=7) return 2;
    int n=std::stoi(argv[1]),seed=std::stoi(argv[2]),hot=std::stoi(argv[3]);
    int sweeps=std::stoi(argv[4]),length=std::stoi(argv[5]);
    if(n<6 || n>72 || length<2 || length>6 || n%length || sweeps<0 || (hot!=0 && hot!=1)) return 2;
    Lattice grid(n,seed,hot);
    for(int s=0;s<sweeps;++s) grid.sweep(4*std::log(double(n)));
    if(argc==7) {
        const Quaternion fixed[3]={{0.5,-0.5,0.5,0.5},{0.5,0.5,-0.5,0.5},{0.5,0.5,0.5,-0.5}};
        if(std::string(argv[6])!="hurwitz")return 2;
        for(auto& row:grid.link) for(int i=0;i<3;++i) row[i+1]=fixed[i];
    }
    int blocks=n/length;
    int count=n*blocks*blocks*blocks;
    std::vector<double> floors(count);
    std::vector<int> chosen(count);
    #pragma omp parallel
    {
        if(!ward_cert::environment_ok()) std::terminate();
        Box box(length);
        #pragma omp for schedule(static)
        for(int index=0;index<count;++index) {
            int t=index%n,b=index/n;
            int x=(b%blocks)*length,y=(b/blocks%blocks)*length,z=(b/(blocks*blocks))*length;
            box.load(grid,t+n*(x+n*(y+n*z)));
            // The dyadic trial values are in units of 1/1024.
            int options[]={0,2,4,6,8,12,16,24,32,48,64,96,128,192,256};
            int lo=0,hi=sizeof(options)/sizeof(*options);
            while(hi-lo>1) {
                int mid=(hi+lo)/2;
                if(box.propose(options[mid]/1024.0)) lo=mid;
                else hi=mid;
            }
            chosen[index]=options[lo];
            double shift=chosen[index]/1024.0;
            if(shift && box.propose(shift)) floors[index]=std::max(0.0,box.certified(shift));
        }
    }
    std::cout<<"boxes "<<n<<" "<<seed<<" "<<hot<<" "<<sweeps<<" "<<length<<" "<<count<<"\n";
    // One certified minimum and its original cube index per physical time.
    for(int t=0;t<n;++t) {
        int worst=t;
        for(int i=t+n;i<count;i+=n) if(floors[i]<floors[worst]) worst=i;
        std::cout<<"slice_floor "<<t<<" "<<worst<<" "<<chosen[worst]<<" "<<std::hexfloat<<floors[worst]<<std::defaultfloat<<"\n";
    }
}
