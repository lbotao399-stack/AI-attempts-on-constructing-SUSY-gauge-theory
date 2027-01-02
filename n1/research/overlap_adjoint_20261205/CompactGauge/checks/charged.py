"""Exact mixed-source mass insertion, kernel pairs and quartic response."""
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident,kron,add,scale,mul,block,pf
from frame import hopping
from finite import exterior


def plus(*polys):
    a={}
    for f in polys:
        for k,v in f.items():
            a[k]=a.get(k,0)+v
    return {k:v for k,v in a.items() if v}


def times(c,f):
    return {k:v*c for k,v in f.items() if c*v}


def wedge(f,g):
    return plus(*({i|j:(-1)**sum((i>>(k+1)).bit_count() for k in range(j.bit_length())
                                  if j>>k & 1)*v*w}
                  for i,v in f.items() for j,w in g.items() if not i&j))


def source(i,f):
    if i<2:
        return times((-1)**i,hopping(1-i,True,f))
    return hopping(i,False,f)


def phi(f,rows):
    out={}
    for k in (0,2,4):
        for s in combinations(range(4),k):
            p,g=f,{0:1}
            for i in reversed(s):
                p=source(i,p)
                g=wedge(rows[i],g)
            out=plus(out,times(p.get((0,1),0),g))
    return out


def contacts(rows):
    out={0:1}
    for i,k in ((0,1),(2,-1)):
        out=wedge(out,plus({0:1},times(k,wedge(rows[i],rows[i+1]))))
    return out


def mass_test():
    I=ident(4)
    C=kron([[-1,0],[0,1]],[[0,1],[-1,0]])
    def lines():
        for c,s in ((Q(3,5),Q(4,5)),(Q(-5,13),Q(12,13)),(0,1),(1,0)):
            yield kron([[c*c,c*s],[-c*s,c*c]],ident(2)),{
                (0,1):c*c,(0,3):c*s,(1,2):-c*s,(2,3):s*s}
        yield kron([[1,0],[0,0]],ident(2)),{(0,1,2,3):1}
        yield kron([[0,0],[0,1]],ident(2)),{():1}
    for D,v in lines():
        for r in (Q(1),Q(2,3),Q(5,4)):
            m=1-r*r
            M=mul(C,add(scale(I,m),scale(D,1-m)))
            # Auxiliary left factors with the dilation included once.
            B=[[2,1,3,1],[-1,3,2,0],[0,1,-3,2],[1,1,0,2]]
            eta=[{1<<(4+j):B[j][i]/r for j in range(4)} for i in range(4)]
            rows=[plus({1<<i:1},eta[i]) for i in range(4)]
            # Keep a second, unobserved unit block. A single 4-mode
            # fragment has Pf(C)=-1, the full even box has Pf(C)=+1.
            null=scale(I,0)
            assert pf(C)==-1 and pf(block(C,null,null,C))==1
            raw=exterior(block(M,null,null,C),
                         [[row.get(1<<k,0) for row in rows]+[0]*4 for k in range(8)])
            inserted=v
            for i,k in ((0,1),(2,-1)):
                inserted=plus(inserted,times(m*k,source(i,source(i+1,inserted))))
            actual=wedge(contacts(rows),phi(inserted,[times(r,x) for x in rows]))
            assert actual==raw
            # Remove the auxiliary contact by multiplication in the source algebra.
            inv={0:1}
            for i,k in ((0,-1),(2,1)):
                inv=wedge(inv,plus({0:1},times(k,wedge(eta[i],eta[i+1]))))
            assert wedge(inv,contacts(eta))=={0:1}
            mixed=wedge(inv,contacts(rows))
            assert mixed.get(1|16)==B[0][1]/r
            assert wedge(inv,raw)==wedge(mixed,phi(inserted,[times(r,x) for x in rows]))


def quartic():
    def d(i,f):
        return {k^(1<<i):v*(-1)**((k% (1<<i)).bit_count()) for k,v in f.items() if k>>i&1}
    def part(k,f):
        return {j:v for j,v in f.items() if j.bit_count()==k}
    W2={3:2,5:-3,9:5,6:3,10:2,12:-4}
    W4={15:7}
    state=plus({0:1},W2,W4,times(Q(1,2),wedge(W2,W2)))
    for i,j in product(range(4),repeat=2):
        # Each held letter is one multiplication plus one contraction.
        a,b={1<<((i+1)%4):1},{1<<((j+2)%4):1}
        second=plus(wedge(b,state),d(j,state))
        changed=plus(wedge(a,second),d(i,second))
        normalized=plus(part(2,changed),times(-changed.get(0,0),W2))
        quad=wedge(plus(a,d(i,W2)),plus(b,d(j,W2)))
        extra=d(i,d(j,W4))
        assert plus(quad,extra)==normalized
        assert (quad!=normalized)==(i!=j)


if __name__=='__main__':
    mass_test()
    quartic()
    print("18 exact mixed source identities and 16 normalized pair responses passed")
