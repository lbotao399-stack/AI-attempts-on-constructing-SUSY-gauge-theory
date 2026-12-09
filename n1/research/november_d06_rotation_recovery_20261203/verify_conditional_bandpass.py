"""Exact algebra/topology checks, not a continuum proof or simulations of Wilson SU(2)."""
from fractions import Fraction as R
from itertools import product, combinations
from math import comb


def thermal():
    checks = 0
    for d,N,b,r in product([1,2,3], [64,80],[1,2,3],[R(2,3),R(7,9),R(15,16)]):
        assert N >= 2*(d+1)*b+3
        c=[(-1)**j*comb(d,j) for j in range(d+1)]
        kernel=lambda t:r**t+r**(N-t)
        D=sum(kernel(t) for t in range(N))
        assert D==(1+r)*(1-r**N)/(1-r)
        t=sum(c[i]*c[j]*kernel(1+(2+i+j)*b) for i in range(d+1) for j in range(d+1))
        W=b*(1-r)/((1+r)*(1-r**N))*(1-r**b)**(2*d)*(r**(1+2*b)+r**(N-1-2*(d+1)*b))
        assert W == b*t/D and W>0 and sum(c)==0
        checks += 1
    print('true two-arc binomial/DC rational identities:',checks)


def conditional():
    N=8; S=(0,1,4,5)
    laws={}
    th=lambda t:(1-t)%N
    xhist=list(product((-1,1),repeat=N))
    Z=0
    for x in xhist:
        # Nontrivial finite-range bond law. Conditional dependence survives across a single cut.
        w=3**sum(x[i]==x[(i+1)%N] for i in range(N))
        F=x[7]-x[6]; mirror=x[th(7)]-x[th(6)]
        Z+=w
        key=tuple(x[t] for t in S)
        rec=laws.setdefault(key,[0,0,0,0])
        for j,h in enumerate((1,F,mirror,F*mirror)): rec[j]+=w*h
    C=0; even=0;odd=0
    for w,u,v,c in laws.values():
        assert c*w==u*v
        C+=R(c,Z);even+=R((u+v)**2,4*w*Z);odd+=R((u-v)**2,4*w*Z)
    assert C==even-odd and even>0 and odd>0
    print('finite two-cut Markov/parity identity:',C, '=',even,'-',odd)


class Mod2Basis:
    def __init__(self, vectors=()):
        self.piv={}
        for v in vectors: self.add(v)
    def add(self,v):
        while v:
            p=v.bit_length()-1
            if p not in self.piv:
                self.piv[p]=v;return 1
            v^=self.piv[p]
        return 0


def topology(n):
    dims=(8,n,n,n); verts=list(product(*(range(i) for i in dims)))
    eid={(v,k):4*i+k for i,v in enumerate(verts) for k in range(4)}
    def step(v,k):
        u=list(v);u[k]=(u[k]+1)%dims[k];return tuple(u)
    def plaque(v,i,j):
        keys=((v,i),(step(v,i),j),(step(v,j),i),(v,j))
        return sum(1<<eid[key] for key in keys)
    def loop(t,k):
        v=(t,0,0,0); p=0
        for _ in range(n): p^=1<<eid[v,k];v=step(v,k)
        return p
    def collar(t0,t1):
        rows=[];edges=set();vertices=set()
        for v in verts:
            if v[0] not in (t0,t1):continue
            vertices.add(v)
            for k in range(4):
                if step(v,k)[0] in (t0,t1):edges.add(eid[v,k])
            for i,j in combinations(range(4),2):
                if step(v,i)[0] in (t0,t1) and step(v,j)[0] in (t0,t1):rows.append(plaque(v,i,j))
        assert len(edges)-len(Mod2Basis(rows).piv)-len(vertices)+1==3
        return rows
    C=collar(1,2)+collar(5,6); cuts=[loop(t,k) for t in (1,5) for k in (1,2,3)]
    br=Mod2Basis(C)
    assert sum(br.add(v) for v in cuts)==6
    for k in (1,2,3):
        faces=[]
        for t in range(1,5):
            v=(t,0,0,0)
            for _ in range(n): faces.append(plaque(v,0,k));v=step(v,k)
        from functools import reduce
        from operator import xor
        assert reduce(xor,faces,0)==loop(1,k)^loop(5,k)
        C+=faces
    br=Mod2Basis(C)
    assert sum(br.add(v) for v in cuts)==3
    print('mod-2 collar H1=3 each, six separate windings -> three common windings after ribbons: T3 period',n)


if __name__=='__main__':
    thermal();conditional()
    for n in (2,3,4):topology(n)
    kappa=R(109845,64000);gamma=(4*kappa-3)*R(15,16)
    assert gamma==R(37107,10240)>3
    print('K=1 one-sided Fisher exponent:',gamma,'>',3)
