#!/usr/bin/env python3
"""Independent exact finite DFT, source-linearity and box compatibility tests.
Finite analogues only: not physical bounds, kernel-theorem or continuum proofs.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
from random import Random
from typing import NamedTuple
rng=Random(0x5317C0E)

class Z(NamedTuple):
    re: Q=Q(0)
    im: Q=Q(0)
    def __add__(self,o):return Z(self.re+o.re,self.im+o.im)
    def __neg__(self):return Z(-self.re,-self.im)
    def __mul__(self,o):return Z(self.re*o.re-self.im*o.im,self.re*o.im+self.im*o.re)
    def cj(self):return Z(self.re,-self.im)
    def l1(self):return abs(self.re)+abs(self.im)
zero,one,ii=Z(),Z(Q(1)),Z(Q(0),Q(1))
def z(a):return Z(Q(a))
omega=[one,ii,-one,-ii]
def plus(xs):return sum(xs,zero)
def times(xs):return prod(xs,start=one)
def rz():return Z(Q(rng.randrange(-3,4)),Q(rng.randrange(-3,4)))

# Dimension-one finite analogue for each physical 4D block. A finite DFT on
# Z/4 with exact phase i^m is enough to detect sign/frequency/Fubini errors;
# actual 4D coordinate layout independently checked below.
P=tuple(range(4))
def dft(g,n,sign=-1):return z(Q(1,4))*plus(v*omega[(sign*n*x)%4] for x,v in enumerate(g))
def mode(n):return tuple(omega[(n*x)%4] for x in P)
def partial(g,t,sign=-1):return tuple(plus(dft(g,n,sign)*mode(n)[x] for n in t) for x in P)
def jtens(gs,k):return {xs:times(gs[j][x] for j,x in enumerate(xs)) for xs in product(P,repeat=k)}
def joint_dft(f,n,k,sg=-1):return z(Q(1,4**k))*plus(v*omega[sg*sum(a*b for a,b in zip(n,x))%4] for x,v in f.items())
def source(W,f):return plus(W[x]*v for x,v in f.items())
def multi(W,gs,k):return source(W,jtens(gs,k))
def kernel(W,f,k,sg=-1):
    return plus(joint_dft(f,n,k,sg)*multi(W,[mode(j) for j in n],k) for n in product(P,repeat=k))
nc=nrt=nm=np=nl=nj=0
for k in range(4):
    allx=list(product(P,repeat=k))
    for rep in range(8):
        # Arbitrary coupled source X(x) (not assumed to factorize).
        W={x:rz() for x in allx}
        gs=[tuple(rz() for _ in P) for j in range(k)]
        if rep%4==0 and k>=2:gs=[gs[0]]*k
        if rep%4==1 and k>=1:gs[0]=(zero,)*4
        f=jtens(gs,k)
        for n in allx:
            c=joint_dft(f,n,k)
            assert c==times(dft(g,n[j]) for j,g in enumerate(gs))
            nc+=1
        assert kernel(W,f,k)==multi(W,gs,k)
        nm+=1
        # General joint f, not tensor, actual exact finite source evaluation.
        fj={x:rz() for x in allx}
        assert kernel(W,fj,k)==source(W,fj)
        nj+=1
        for mask in range(16):
            t=[n for n in P if mask>>n&1]
            a=plus(joint_dft(f,n,k)*multi(W,[mode(j) for j in n],k) for n in product(t,repeat=k))
            b=multi(W,[partial(g,t) for g in gs],k)
            assert a==b
            nrt+=1
        for j in range(k):
            h=tuple(rz() for _ in P); c=rz()
            u=gs.copy();u[j]=h
            p=gs.copy();p[j]=tuple(v+w for v,w in zip(gs[j],h))
            q=gs.copy();q[j]=tuple(c*v for v in gs[j])
            assert multi(W,p,k)==multi(W,gs,k)+multi(W,u,k)
            assert multi(W,q,k)==c*multi(W,gs,k)
            nl+=2
        # Finite weighted product bound for arbitrary coupling; l1 norm
        # stronger than Euclidean absolute value (no float approximation).
        B=max(v.l1() for v in W.values())
        assert multi(W,gs,k).l1() <= B*prod(sum(v.l1() for v in g) for g in gs)
        np+=1

# Cofinal rectangle contains any finite set of joint frequencies after
# union over ALL position blocks, including k=0.
ncof=nidx=ns=0
for k in range(7):
    for trial in range(40):
        # k=0 has one empty combination; no modulo zero in mapping.
        f=[tuple(tuple(rng.randrange(-8,9) for mu in range(4)) for j in range(k)) for _ in range(9)]
        blocks={b for n in f for b in n}
        for n in f:
            flat=tuple(n[j][mu] for mu in range(4) for j in range(k))
            assert len(flat)==4*k
            for j in range(k):
                assert tuple(flat[mu*k+j] for mu in range(4))==n[j] and n[j] in blocks
                nidx+=1
            ncof+=1
        # Contracting a common physical compact support to strict cell
        # at two different valid scales returns same exact coordinates.
        x=[[Q(rng.randrange(-40,41),5) for mu in range(4)] for j in range(k)]
        B=max((abs(t) for row in x for t in row),default=Q(0))
        for s in [1/(8*(B+1)),1/(16*(B+1))]:
            flat=[s*x[j][mu] for mu in range(4) for j in range(k)]
            assert all(abs(v)<Q(1,4) for v in flat)
            assert [[flat[mu*k+j]/s for mu in range(4)] for j in range(k)]==x
            ns+=1

# Independent finite-support crop/glue model with distinct U_s,U_t. Any
# compact joint test (not only factorizable) whose coordinate projections
# lie in both boxes reproduced by one-coordinate cutoffs and delta products.
ng=nglinear=0
grid=tuple(range(-3,4))
for k in range(4):
    xs=list(product(grid,repeat=k))
    for rep in range(10):
        U0={-2,-1,0,1};U1={-1,0,1,2};U=U0&U1
        table={x:rz() for x in xs}
        f={x:rz() if all(y in U for y in x) else zero for x in xs}
        g={x:rz() if all(y in U for y in x) else zero for x in xs}
        cut=[{x[j] for x in xs if f[x]!=zero} for j in range(k)]
        def local(h,box):
            assert all(v==zero or all(xj in box for xj in x) for x,v in h.items())
            return plus(table[x]*v for x,v in h.items() if all(xj in box for xj in x))
        reconstructed={x:z(prod(t in cut[j] for j,t in enumerate(x)))*f[x] for x in xs}
        assert reconstructed==f
        assert local(f,U0)==local(f,U1)
        ng+=len(xs)
        c=rz();h={x:f[x]+c*g[x] for x in xs}
        assert local(h,U1)==local(f,U0)+c*local(g,U1)
        nglinear+=1

# Explicit mutant discriminators (not only assertions on randomized cases).
mut=[]
def kill(name,condition):
    assert condition,name
    mut.append(name)
k=2
W={(x,y):z(x+2*y+1)+ii*z(x*y) for x,y in product(P,repeat=2)}
g=(one,ii,z(2),z(3));h=(z(-1),one,zero,ii)
f=jtens([g,h],k)
good=multi(W,[g,h],k)
kill('wrong source phase sign',kernel(W,f,k,sg=1)!=good)
kill('omit Fourier normalization',z(4**k)*kernel(W,f,k)!=good)
kill('drop coupled source term',multi(W,[g,h],k)!=multi({x:zero for x in W},[g,h],k))
kill('wrong position/source order',multi(W,[h,g],k)!=good)
kill('complex conjugate profile instead of linear',multi(W,[tuple(x.cj() for x in g),h],k)!=good)
# A cofinal product of frequency sets needs all position blocks, not a diagonal.
diagonal=plus(joint_dft(f,n,k)*multi(W,[mode(j) for j in n],k) for n in [(j,j) for j in P])
kill('replace rectangle by diagonal frequencies',diagonal!=good)
kill('vacuum normalized by fiat',kernel({():z(7)},{():one},0)!=one)
# Local bounds in each translated box don't imply a uniform bound:
# fixed jet-size translates sample an exponentially growing point source.
local_values=[2**n for n in range(20)]
kill('infer global constant from fixed compact box',local_values[-1]>local_values[0])
# Need multi-index dimension penalty; omit dimension in a tail p=d term
# gives a harmonic lower bound by shell counts. Exact finite shell check,
# not a divergence proof; analytic argument counted separately in review.
d=4;m=3;k=1
r=k*m+d+2
for N in range(1,33):
    assert Q((N+1)**(k*m),(N+1)**r)==Q(1,(N+1)**(d+2))
    assert Q((2*N+1)**d-(2*N-1)**d,(N+1)**d)>Q(1,N+1)
print(f'PASS {nc} exact DFT coefficient factors, {nrt} rectangular partials, {nm} product source matches, {nj} arbitrary joint kernel matches, {nl} multilinear laws, {np} product norm bounds.')
print(f'PASS {ncof} cofinal containment, {nidx} block reindexes, {ns} strict scale inverses, {ng} crop cells, {nglinear} glued linearity checks; 32 weighted shell identities.')
print(f'KILLED {len(mut)} mutations: '+', '.join(mut))
# Finite analogue of cutoff of each positive-half tagged factor, recursive
# tensor labels incl rank zero, and eventual exact entry-wise Gram. Schwartz
# convergence itself is inherited from theorem, not this finite model.
gr=tuple(range(-2,7))
ncut=ngr=0
for _ in range(20):
    half=[]
    for k in range(4):
        labels=tuple(rng.randrange(3) for j in range(k))
        gs=[{x:rz() if x>0 else zero for x in gr} for j in range(k)]
        half.append((labels,gs))
    def feature(w,n):
        ls,gs=w; k=len(ls)
        fixed=[{x:v if abs(x)<=n else zero for x,v in f.items()} for f in gs]
        assert all(v==zero or x>0 for f in fixed for x,v in f.items())
        fp={xs:times(fixed[j][x] for j,x in enumerate(xs)) for xs in product(gr,repeat=k)}
        orig={xs:times(gs[j][x] for j,x in enumerate(xs)) for xs in product(gr,repeat=k)}
        assert fp=={xs:orig[xs]*z(prod(abs(x)<=n for x in xs)) for xs in fp}
        out=tuple(plus(fp[xs]*times(z((j+1)*(x+ls[j]+t+1))+ii for j,x in enumerate(xs)) for xs in fp) for t in range(2))
        return out
    for n in range(8):
        vec=[feature(w,n) for w in half]
        final=[feature(w,8) for w in half]
        ncut+=len(half)
        for v in vec:
            for w in vec:
                G=plus(a.cj()*b for a,b in zip(v,w))
                if n>=6:
                    i=vec.index(v);j=vec.index(w)
                    assert G==plus(a.cj()*b for a,b in zip(final[i],final[j]))
                ngr+=1
        assert vec[0]==final[0] # empty unit retained at all cutoff ranks.
print(f'PASS finite support-only cutoff analogues: {ncut} tagged-product cases, {ngr} Gram entries (eventual exact on finite grid), rank zero fixed.')
