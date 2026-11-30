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

#include "neumann_columns.hpp"

namespace {
using namespace ward_neumann;
std::vector<int> report_column_floor(const std::vector<double>& floors,int n,int seed,int hot,int sweeps,
                         int length,int offset,bool diagonal) {
    const int spatial_num=diagonal ? length : 1;
    const int spatial_den=diagonal ? length-1 : 1;
    const int columns=static_cast<int>(floors.size())/n;
    std::vector<int> lower(columns);
    #pragma omp parallel
    {
        std::vector<int> potential(n),witness(n);
        #pragma omp for schedule(static)
        for(int b=0;b<columns;++b) lower[b]=temporal_floor(floors,b*n,n,potential,witness,spatial_num,spatial_den);
    }
    int worst=int(std::min_element(lower.begin(),lower.end())-lower.begin());
    std::vector<int> potential(n),witness(n);
    int bound=temporal_floor(floors,worst*n,n,potential,witness,spatial_num,spatial_den);
    if(bound!=lower[worst]) throw std::runtime_error("Nonreproducible tube witness");
    if(diagonal) std::cout<<"tiling "<<offset<<" ";
    std::cout<<"tubes "<<n<<" "<<seed<<" "<<hot<<" "<<sweeps<<" "<<length<<" "<<columns
             <<" "<<worst<<" "<<bound<<"\n";
    for(int t=0;t<n;++t) std::cout<<"tube_row "<<t<<" "<<potential[t]<<" "<<witness[t]<<"\n";
    return lower;
}

}

int main(int argc,char** argv) {
    if(argc<6 || argc>9) return 2;
    int n=std::stoi(argv[1]),seed=std::stoi(argv[2]),hot=std::stoi(argv[3]);
    int sweeps=std::stoi(argv[4]),length=std::stoi(argv[5]);
    bool sliding=false,fixture=false,tubes=false,diagonal=false;
    for(int i=6;i<argc;++i) {
        std::string option=argv[i];
        if(option=="sliding") sliding=true;
        else if(option=="diagonal") diagonal=true;
        else if(option=="tubes") tubes=true;
        else if(option=="hurwitz") fixture=true;
        else return 2;
    }
    if((int(sliding)+int(tubes)+int(diagonal)>1) || n<6 || n>108 || length<2 || length>6 || (!sliding && n%length) ||
       sweeps<0 || (hot!=0 && hot!=1)) return 2;
    Lattice grid(n,seed,hot);
    for(int s=0;s<sweeps;++s) grid.sweep(4*std::log(double(n)));
    if(fixture) {
        const Quaternion fixed[3]={{0.5,-0.5,0.5,0.5},{0.5,0.5,-0.5,0.5},{0.5,0.5,0.5,-0.5}};
        for(auto& row:grid.link) for(int i=0;i<3;++i) row[i+1]=fixed[i];
    }
    int step=sliding ? 1 : length;
    int blocks=n/step;
    int count=n*blocks*blocks*blocks;
    std::vector<double> floors(count);
    std::vector<int> chosen(count);
    if(diagonal || tubes) {
        const int tilings=diagonal ? length : 1;
        std::vector<std::vector<int>> tile_bounds;
        for(int offset=0;offset<tilings;++offset) {
            spatial_floors(grid,n,length,step,blocks,offset,diagonal,floors,chosen);
            tile_bounds.push_back(report_column_floor(floors,n,seed,hot,sweeps,length,offset,diagonal));
        }
        if(diagonal) {
            std::vector<int> sums(n*n*n);
            #pragma omp parallel for schedule(static)
            for(int site=0;site<n*n*n;++site) {
                int x=site%n,y=site/n%n,z=site/(n*n);
                for(int offset=0;offset<tilings;++offset) {
                    int bx=((x-offset+n)%n)/length;
                    int by=((y-offset+n)%n)/length;
                    int bz=((z-offset+n)%n)/length;
                    int col=bx+blocks*(by+blocks*bz);
                    sums[site]+=tile_bounds[offset][col];
                }
            }
            int worst=int(std::min_element(sums.begin(),sums.end())-sums.begin());
            std::cout<<"site_floor "<<n<<" "<<seed<<" "<<hot<<" "<<length<<" "<<worst<<" "<<sums[worst]<<"\n";
            // Preserve every column's lower endpoint for an exact torus-wide replay.
            for(int offset=0;offset<tilings;++offset) {
                std::cout<<"tile_values "<<offset;
                for(int value:tile_bounds[offset]) std::cout<<" "<<value;
                std::cout<<"\n";
            }
        }
        return 0;
    }
    spatial_floors(grid,n,length,step,blocks,0,false,floors,chosen);
    if(sliding) {
        std::vector<double> cover(count);
        #pragma omp parallel for schedule(static)
        for(int i=0;i<count;++i) {
            int t=i%n,p=i/n;
            int x=p%n,y=p/n%n,z=p/(n*n);
            double sum=0;
            for(int dx=0;dx<length;++dx) for(int dy=0;dy<length;++dy) for(int dz=0;dz<length;++dz) {
                int start=(x-dx+n)%n+n*((y-dy+n)%n+n*((z-dz+n)%n));
                sum=down(sum+floors[t+n*start]);
            }
            cover[i]=std::max(0.0,down(sum/(length*length*(length-1))));
        }
        floors.swap(cover);
    }
    std::cout<<(sliding ? "cover " : "boxes ")<<n<<" "<<seed<<" "<<hot<<" "<<sweeps<<" "<<length<<" "<<count<<"\n";
    // One certified minimum and its original cube index per physical time.
    for(int t=0;t<n;++t) {
        int worst=t;
        for(int i=t+n;i<count;i+=n) if(floors[i]<floors[worst]) worst=i;
        std::cout<<"slice_floor "<<t<<" "<<worst<<" "<<(sliding ? -1 : chosen[worst])<<" "<<std::hexfloat<<floors[worst]<<std::defaultfloat<<"\n";
    }
}
