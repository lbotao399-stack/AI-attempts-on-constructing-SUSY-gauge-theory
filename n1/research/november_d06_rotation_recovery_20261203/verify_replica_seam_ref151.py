#!/usr/bin/env python3
"""Independent exact checks for R151: S3 frame integrals, signed exchange, odds prices."""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
from hashlib import sha1
import random
import sys
root=Path(sys.argv[1])
pins={
'cut_renyi150.md':'28028b6a780928c797a6d12adde025325443cc59',
'marked_boundary_cross150.md':'511f5cb87c7653d460154547170c112f4163b6b6',
'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96'}
for name,sha in pins.items():
    b=(root/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha

# S3 is a nonabelian *test of the group/frame argument*, not a Wilson simulation.
G=list(permutations(range(3))); n=len(G); I=range(n); eid=0
mt=[[G.index(tuple(x[y[z]] for z in range(3))) for y in G] for x in G]
inv=[next(j for j in I if mt[i][j]==eid and mt[j][i]==eid) for i in I]
conj=lambda h,x:mt[mt[h][x]][inv[h]]
cc=lambda x:sum(G[x][i]==i for i in range(3))
# Mixed raw seam: invariant in one common frame but not in two separate frames.
def W(x,y): return 1+cc(mt[x][y])**2+int(mt[x][y]==eid)
# Distinct boundary sites of the middle shell have relative frame mediated by
# an internal transport v.  Internal weight is invariant under their *independent*
# endpoint gauges (left and right). Its two endpoints are not independent sites
# under the interacting measure.
def U(l,r,v): return 2+cc(mt[l][conj(v,r)])+int(l==conj(v,r))
K=[[F(sum(W(i,conj(u,j)) for u in I),n) for j in I] for i in I]
gchecks=0
for i,j,a,b in product(I,repeat=4):
    assert K[i][j]==K[conj(a,i)][conj(b,j)]
    gchecks+=1
for y in I:
    raw=[0,0]; tw=[F(0),F(0)]
    for x,l,r,v in product(I,repeat=4):
        co=U(l,r,v)*(2+cc(x))
        wa=co*W(x,l)*W(r,y); wb=co*K[x][l]*K[r][y]
        for k,o in enumerate((1,cc(x)-1)):
            raw[k]+=wa*o; tw[k]+=wb*o
        gchecks+=1
    assert raw==tw; assert F(raw[1],raw[0])==tw[1]/tw[0]
# A shared relative frame at the two seams would generally break factorization.
a=G.index((1,0,2)); weights=[W(a,conj(u,a)) for u in I]
assert F(sum(x*x for x in weights),n)>F(sum(weights),n)**2

# Independent path enumeration for heterogeneous open chains, including neg. t.
rng=random.Random(82548); checked=neg=odd=0
for trial in range(14):
    k=1+trial%3
    w=[[1+rng.randrange(6) for _ in range(2)] for _ in range(k+1)]
    E=[[[1+rng.randrange(9) for _ in range(2)] for _ in range(2)] for _ in range(k)]
    f=[-1,2]; g=[2,-3]
    paths=list(product(range(2),repeat=k+1))
    def Wt(a):
        v=1
        for i,z in enumerate(a): v*=w[i][z]
        for i,e in enumerate(E): v*=e[a[i]][a[i+1]]
        return v
    wt={a:Wt(a) for a in paths}
    Z=sum(wt.values()); Zd=[sum(wt[a] for a in paths if a[-1]==y) for y in (0,1)]
    ef=sum(wt[a]*f[a[0]] for a in paths)/F(Z)
    eg=sum(wt[a]*g[a[-1]] for a in paths)/F(Z)
    cov=sum(wt[a]*f[a[0]]*g[a[-1]] for a in paths)/F(Z)-ef*eg
    cond=[sum(wt[a]*f[a[0]] for a in paths if a[-1]==y)/F(Zd[y]) for y in (0,1)]
    acc=[[0,0],[0,0]]; aw=F(0); ac=0; raw_signed=F(0); raw_abs=F(0); weak_signed=F(0); pos=F(0)
    for a,b in product(paths,repeat=2):
        T=F(1)
        for i,e in enumerate(E):
            p=e[a[i]][a[i+1]]*e[b[i]][b[i+1]]
            q=e[a[i]][b[i+1]]*e[b[i]][a[i+1]]
            t=F(p-q,p+q); T*=t; assert abs(t)<1
            neg+=int(t<0)
        df=f[a[0]]-f[b[0]]; dg=g[a[-1]]-g[b[-1]]
        coeff=F(wt[a]*wt[b],Z**2)
        acc[a[-1]][b[-1]]+=wt[a]*wt[b]*df*T
        term=coeff*df*dg*T/2; ac+=term
        if abs(T)<=F(1,8):
            aw+=abs(term); pos+=coeff
            raw_signed+=coeff*df*dg/2; raw_abs+=coeff*abs(df*dg)/2; weak_signed+=term
        checked+=1
    for y,yp in product((0,1),repeat=2):
        assert acc[y][yp]/(Zd[y]*Zd[yp])==cond[y]-cond[yp]
    assert ac==cov; assert aw <= F(3*5,2*8)*pos
    # Restricted signed two-copy identity still holds: the event is swap-invariant.
    assert raw_signed==weak_signed
    if raw_abs>aw: odd+=1
assert neg>0 and odd>0
# No typical attenuation follows: finite positive two-state kernels can approach
# perfect transmission to arbitrary precision on long chains. Conditional on
# both labels distinct and aligned, the kernel odds give almost no suppression.
for k in (2,5,23,64):
    w=1000*k
    t=F(w*w-1,w*w+1)
    assert t**k>F(99,100)
print(f"PASS {len(pins)} source blobs; {gchecks} finite nonabelian frame and interacting-path checks, a shared-frame failure fixture, {checked} signed replica-path checks ({neg} negative edge transmissions), {odd} restricted signed-vs-absolute fixtures, and four strong-transmission counterchecks. No Wilson typical-rate test.")
