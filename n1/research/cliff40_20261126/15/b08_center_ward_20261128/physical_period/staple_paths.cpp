// Reconstruct the six paths of the Wilson staple from the same stored binary64 links.
#include "../wilson_lattice.hpp"
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    int n=std::stoi(argv[1]),seed=std::stoi(argv[2]),hot=std::stoi(argv[3]);
    Lattice grid(n,seed,hot);
    for(int i=0;i<8;++i) grid.sweep(4*std::log(double(n)));
    auto emit=[](Quaternion q) {
        std::cout<<" "<<q.w<<" "<<q.x<<" "<<q.y<<" "<<q.z;
    };
    std::cout<<std::hexfloat;
    for(int origin:{0,n/3}) for(int time:{n-2,n-4}) {
        int site=n*(seed%(n*n*n))+(origin+time)%n;
        int ahead=grid.neighbor[site][0];
        std::cout<<"staple "<<n<<" "<<seed<<" "<<hot<<" "<<origin<<" "<<time;
        emit(grid.link[site][0]); emit(grid.staple(site,0)); std::cout<<"\n";
        for(int nu=1;nu<=3;++nu) {
            int up=grid.neighbor[site][2*nu],down=grid.neighbor[site][2*nu+1];
            std::cout<<"forward"; emit(grid.link[site][nu]); emit(grid.link[up][0]); emit(grid.link[ahead][nu]); std::cout<<"\n";
            std::cout<<"backward"; emit(grid.link[down][nu]); emit(grid.link[down][0]); emit(grid.link[grid.neighbor[down][0]][nu]); std::cout<<"\n";
        }
    }
}
