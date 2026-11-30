"""Check both cross blocks against fresh solves after simultaneous bond replacements."""
from pathlib import Path
import os
import subprocess
import tempfile
import numpy as np

from conditional import bond_update, evaluate, read_records
from paired_cubature import conditioned, data

HERE=Path(__file__).resolve().parent
WRAPPER=r'''
#define main ward_cli
#include "ward.cpp"
#undef main
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    int n=9,seed=321,space=seed%(n*n*n);
    Lattice grid(n,seed,true);
    const int x=space*n+n-2,y=x-2;
    const Quaternion old[]={grid.link[x][0],grid.link[y][0]};
    const Quaternion changed[]={{0.5,0.5,-0.5,0.5},{0.5,-0.5,0.5,0.5}};
    for(int mask=0;mask<4;++mask) {
        grid.link[x][0]=mask&1 ? changed[0] : old[0];
        grid.link[y][0]=mask&2 ? changed[1] : old[1];
        if(mask==0) {
            setenv("WARD_BOND_RESPONSE","1",1);setenv("WARD_BOND_PAIR","1",1);
        } else {
            unsetenv("WARD_BOND_RESPONSE");unsetenv("WARD_BOND_PAIR");
        }
        double m=std::stod(argv[1]);
        std::cout<<std::setprecision(17)<<"field "<<n<<" "<<seed<<" 1 0 "<<m<<" "<<4*std::log(double(n))<<"\n";
        std::cout<<"spatial_gap "<<std::hexfloat<<ward_cert::spatial_gap(grid)<<std::defaultfloat<<"\n";
        measure(grid,m,1e-13,768,space);
    }
}
'''


def main():
    q=np.array([[.5,.5,-.5,.5],[.5,-.5,.5,.5]])
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        source=root/'change.cpp'; source.write_text(WRAPPER)
        exe=root/'change'
        subprocess.run(['c++','-O2','-std=c++17','-fno-fast-math','-ffp-contract=off',
                        '-I',str(HERE),str(source),'-o',str(exe)],check=True)
        for m in ('0.00038580246913580245','-0.00038580246913580245'):
            output=subprocess.check_output([str(exe),m],text=True,env=dict(os.environ,WARD_SKIP_CERT='1'))
            bodies=['field '+b for b in output.split('field ')[1:]]
            a,b=data(bodies[0])
            for first,second,q1,q2,mask in ((a,b,q[0],q[1],1),(b,a,q[1],q[0],2)):
                v,after=conditioned(first,second,q1)
                rows=np.array(next(read_records(bodies[mask].splitlines()))['rows'])
                np.testing.assert_allclose(after['rows'],rows,rtol=0,atol=5e-13)
                w,marks=evaluate(after,q2[None,:])
                final=np.array(next(read_records(bodies[3].splitlines()))['rows'])
                np.testing.assert_allclose(marks[0]/w[0],final,rtol=0,atol=5e-13)
                local=np.block([[first['local'],second['other']],[first['other'],second['local']]])
                change=np.zeros((24,24))
                change[:12,:12]=bond_update(first['old'],q1[None,:])[0]
                change[12:,12:]=bond_update(second['old'],q2[None,:])[0]
                det=np.linalg.det(np.eye(24)+np.einsum("ij,jk->ik",change,local,optimize=False))
                np.testing.assert_allclose((v*w[0])**2,det,rtol=0,atol=3e-12)
    print('Both masses, both orders, single and paired direct Ward solves, and joint determinants pass.')


if __name__=='__main__':
    main()
