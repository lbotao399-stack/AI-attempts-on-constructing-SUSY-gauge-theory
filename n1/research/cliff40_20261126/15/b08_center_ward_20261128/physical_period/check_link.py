"""Compare the reduced update to direct solves on five prescribed noncommuting replacements."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from conditional import evaluate, integrate, read_records, rotation

WRAPPER=r'''
#define main physical_period_cli
#include "ward.cpp"
#undef main
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    Lattice l(5,321,true);
    for(int i=0;i<2;++i) l.sweep(4*std::log(5.0));
    std::ifstream input(argv[1],std::ios::binary);
    Quaternion q;
    input.read(reinterpret_cast<char*>(&q),sizeof(q));
    if(!input) return 2;
    int space=321%(5*5*5);
    l.link[5*space+3][0]=q;
    double m=std::stod(argv[2]);
    std::cout<<std::setprecision(17)<<"field 5 321 1 2 "<<m<<" "<<4*std::log(5.0)<<"\n";
    measure(l,m,1e-12,768,space);
}
'''


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler',default='c++')
    args=parser.parse_args()
    rng=np.random.default_rng(207149)
    chosen=rng.normal(size=(5,4))
    chosen/=np.linalg.norm(chosen,axis=1,keepdims=True)
    env=dict(os.environ,OMP_NUM_THREADS='1',WARD_SKIP_CERT='1')
    with tempfile.TemporaryDirectory() as temp:
        temp=Path(temp)
        wrapper=temp/'wrapper.cpp';wrapper.write_text(WRAPPER)
        common=[args.compiler,'-O2','-std=c++17','-fno-fast-math','-ffp-contract=off','-I',str(HERE)]
        subprocess.run([*common,str(HERE/'ward.cpp'),'-o',str(temp/'full')],check=True)
        subprocess.run([*common,str(wrapper),'-o',str(temp/'change')],check=True)
        original=subprocess.run([str(temp/'full'),'5','321','1','2','0.00038580246913580245,-0.00038580246913580245',
                                 '1e-12','768'],env=dict(env,WARD_BOND_RESPONSE='1'),text=True,capture_output=True,check=True)
        for record in read_records(original.stdout.splitlines()):
            record['rows']=np.array(record['rows'])
            weights,marks=evaluate(record,chosen)
            for i,q in enumerate(chosen):
                file=temp/'q.bin';q.tofile(file)
                observed=subprocess.run([str(temp/'change'),str(file),str(record['m'])],env=env,
                                        text=True,capture_output=True,check=True)
                rows=np.array(next(read_records(observed.stdout.splitlines()))['rows'])
                np.testing.assert_allclose(marks[i],weights[i]*rows,rtol=0,atol=3e-10)
                diff=rotation(q)-rotation(record['old'])
                change=np.zeros((12,12))
                for s in range(4):
                    sl=slice(3*s,3*s+3)
                    change[sl,sl]=-diff.T if s<2 else -diff
                np.testing.assert_allclose(weights[i]**2,np.linalg.det(np.eye(12)+change@record['local']),
                                           rtol=0,atol=2e-12)
            avg1,marks1,*_=integrate(record,9)
            avg2,marks2,*_=integrate(record,15)
            np.testing.assert_allclose(avg1,avg2,rtol=0,atol=3e-13)
            np.testing.assert_allclose(marks1,marks2,rtol=0,atol=3e-13)
    print("Ten replaced-link field solves, ten local determinants and two radial order comparisons passed.")


if __name__=='__main__':
    main()
