"""Compare global sea quadrature with a direct diagonalization on the odd thermal torus."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import bsr_matrix

from sea_quadrature import read

HERE=Path(__file__).resolve().parent
REFERENCE='5c12a45b9af8253e236a7a7b3513906907ccb7db'
SOURCE='n1/research/october_ym_majorana_20261124/wilson/ward_ensemble'
# Reproduce the raw integer probe independently of the Wilson matrix driver.
noise_source='''
#include <cstdint>
#include <iostream>
#include <random>
int main(int argc, char** argv) {
    std::mt19937_64 random(std::stoull(argv[1]));
    for(int i=0;i<972;++i) std::cout<<char(random()&3);
    return 0;
}
'''


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        root=Path(scratch)
        for name in ('wilson_gauge','ward_sample','hermitian','spatial_ward'):
            (root/(name+'.py')).write_bytes(subprocess.check_output(
                ['git','-C',str(HERE),'show',f'{REFERENCE}:{SOURCE}/{name}.py']))
        sys.path.insert(0,str(root))
        from ward_sample import PROJECTORS, shifts
        (root/'noise.cpp').write_text(noise_source)
        for path in (HERE/'ward.cpp',root/'noise.cpp'):
            subprocess.run([args.cxx,'-std=c++17','-O2','-fno-fast-math','-ffp-contract=off',path,
                            '-o',root/path.stem],check=True)
        env=dict(os.environ,WARD_SPATIAL_GAP='1',WARD_SEA_STEPS='18',WARD_SEA_PROBES='3')
        sample=subprocess.check_output([root/'ward','3','149','1','8','0.00038580246913580245,-0.00038580246913580245',
                                        '1e-12','800',root/'links'],env=env,text=True)
        records=list(read(sample.splitlines()))
        assert len(records)==6
        # Pinned module orders time first in a row-major four-index array.
        n=3;V=n**4
        links=np.fromfile(root/'links').reshape((n,)*4+(4,4)).transpose(3,2,1,0,4,5).reshape(-1,4,4)
        coords=np.indices((n,)*4).reshape(4,-1).T
        index=np.arange(V).reshape((n,)*4)
        geo=(coords,*[np.stack([np.roll(index,step,axis=i).ravel() for i in range(4)],axis=1) for step in (-1,1)])
        walk,rot=shifts(links,geo)
        for m in (1/2592,-1/2592):
            blocks=[];cols=[]
            for site in range(V):
                blocks.append((4+m)*np.eye(12));cols.append(site)
                for direction in range(8):
                    blocks.append(-np.kron(PROJECTORS[direction],rot[direction,site]))
                    cols.append(walk[direction,site])
            dw=bsr_matrix((np.array(blocks),cols,np.arange(0,9*(V+1),9)),shape=(12*V,12*V)).tocsc()
            eigen,vectors=eigh((dw.getH()@dw).toarray())
            mean=(4+m)**2+4
            assert abs(eigen.mean()-mean)<5e-13 and eigen[0]>0
            for row in (r for r in records if r['m']==m):
                raw=np.frombuffer(subprocess.check_output([root/'noise',str(row['noise'])]),dtype=np.uint8)
                v=np.array([1,-1,1j,-1j])[raw].reshape((n,)*4+(12,)).transpose(3,2,1,0,4).ravel()
                weights=np.abs(np.einsum("ij,i->j",vectors.conj(),v,optimize=False))**2
                exact=np.sum(weights*(np.log(eigen)-(eigen-mean)/mean))/4
                assert row['lower']<exact<row['upper'] and row['upper']-row['lower']<1
        print('Six Gauss/Radau global sea projections enclose their direct dense values.')


if __name__=='__main__':
    main()
