"""Compare the outward shortest-path calculation with powers of the full thermal stencil."""
from fractions import Fraction as F
from pathlib import Path
import struct
import subprocess
import tempfile

import sympy as sp
from certify_check import adj, inv, mul

HERE=Path(__file__).resolve().parent
N=9

def links():
    return [[tuple(sp.Rational(s,2) for s in (1,(-1)**((t*t+j+1)%3),
                 (-1)**((2*t+j*j)%5),(-1)**((t*j+t+2*j)%7))) for j in range(4)]
            for t in range(N)]

def reference(gauge):
    pauli=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
    gamma=[sp.diag(1,1,-1,-1)]+[sp.zeros(2).row_join(sp.I*s).col_join(
               (-sp.I*s).row_join(sp.zeros(2))) for s in pauli]
    chi=[]; mixing=[]
    for t in range(N):
        field=[sp.zeros(4) for _ in range(3)]
        mix=[sp.zeros(4) for _ in range(3)]
        for mu in range(4):
            for nu in range(mu+1,4):
                steps=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
                for offset in range(4):
                    time=t; q=(1,0,0,0)
                    for direction,sign in steps[offset:]+steps[:offset]:
                        nxt=(time+sign*(direction==0))%N
                        q=mul(q,gauge[time][direction] if sign==1 else inv(gauge[nxt][direction]))
                        time=nxt
                    for c in range(3):
                        field[c]+=q[c+1]*gamma[mu]*gamma[nu]/2
                        if mu==0:mix[c]+=q[c+1]*gamma[nu]/2
        chi.append(field);mixing.append(mix)
    # The spatially constant sector retains both temporal directions and all six spatial hops.
    identity=sp.eye(4)
    spatial=[sum((sp.kronecker_product((identity-direction*gamma[mu])/2,
                 adj(gauge[t][mu]) if direction==1 else adj(gauge[t][mu]).T)
                 for direction in (-1,1) for mu in (1,2,3)),sp.zeros(12)) for t in range(N)]
    temporal=[sp.kronecker_product((identity-gamma[0])/2,adj(gauge[t][0])) for t in range(N)]
    backward=[sp.kronecker_product((identity+gamma[0])/2,adj(gauge[t][0]).T) for t in range(N)]
    totals={}
    for origin in range(N):
        v=[sp.zeros(12,4) for _ in range(N)]
        v[0]=sp.Matrix(12,4,lambda i,j:chi[origin][i%3][i//3,j])
        for length in range(1,N//3+1):
            v=[spatial[(origin+t)%N]*v[t]+(-1 if t==N-1 else 1)*temporal[(origin+t)%N]*v[(t+1)%N]
                  +(-1 if t==0 else 1)*backward[(origin+t-1)%N]*v[(t-1)%N] for t in range(N)]
            d=N//3-1
            if length<d:continue
            for ch in (1,2):
                for cut,sign in ((d,1),(d+2,-1)):
                    s=(origin+cut)%N
                    blocks=mixing[s] if ch==1 else [a*gamma[0] for a in chi[s]]
                    row=sp.Matrix(4,12,lambda i,j:blocks[j%3][i,j//3])
                    trace=row*v[cut]
                    for j,proj in enumerate([identity,gamma[0]]):
                        key=length-d,ch,j
                        totals[key]=totals.get(key,0)+sign*sp.re(sp.trace(proj*trace))/(2*N)
    return {key:sp.expand(value) for key,value in totals.items()}

def main():
    gauge=links()
    exact=reference(gauge)
    driver=(HERE/'heavy_orbit.cpp').read_text().split('int main(',1)[0]+"""
int main(int argc,char** argv) {
    Lattice l(9,0,false);
    std::ifstream in(argv[1],std::ios::binary);
    in.read(reinterpret_cast<char*>(l.link.data()),l.volume*sizeof(l.link[0]));
    if(!in) return 1;
    auto out=measure(l);
    for(int k=0;k<2;++k) for(int ch=0;ch<2;++ch) for(int j=0;j<2;++j)
        std::cout<<k<<" "<<ch+1<<" "<<j<<" "<<std::hexfloat<<out[k][ch][j].lo<<" "<<out[k][ch][j].hi<<"\\n";
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        (root/'fixture.cpp').write_text(driver)
        time_column = b''.join(struct.pack('=4d', *quaternion) for site in gauge for quaternion in site)
        (root/'links').write_bytes(time_column * N**3)
        subprocess.run(['c++','-std=c++17','-O2','-fno-fast-math','-ffp-contract=off','-I',str(HERE),
                        str(root/'fixture.cpp'),'-o',str(root/'fixture')],check=True)
        lines=subprocess.check_output([root/'fixture',root/'links'],text=True).splitlines()
    assert len(lines)==len(exact)==8
    seen=set()
    for line in lines:
        k,ch,j,lo,hi=line.split()
        key=tuple(map(int,(k,ch,j)))
        assert key not in seen
        seen.add(key)
        left,right=[F(float.fromhex(s)) for s in (lo,hi)]
        assert left<=F(exact[key])<=right and right-left<F(1,10**7),(key,exact[key],lo,hi)
    assert all(v!=0 for v in exact.values())
    print('Eight rational coefficients on the noncommuting nine-slice thermal fixture passed.')
if __name__=='__main__':
    main()
