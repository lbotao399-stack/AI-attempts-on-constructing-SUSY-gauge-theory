"""Exact finite analogue, not a Wilson asymptotic proof. Unit-normalized probabilities."""
from itertools import product
from fractions import Fraction as F
G=range(8)
def mul(x,y):
    a,b=x//2,y//2
    neg=(x%2)^(y%2)
    if a==0 or b==0: out=max(a,b)
    elif a==b: out=0; neg^=1
    else:
        out=6-a-b
        if (a,b) not in ((1,2),(2,3),(3,1)): neg^=1
    return 2*out+neg
def inv(x): return x if x<2 else x^1
def prodgr(seq):
    v=0
    for x in seq: v=mul(v,x)
    return v
def conv(p,q):
    return [sum(p[x]*q[mul(inv(x),z)] for x in G) for z in G]
def weights(kind):
    w=([12,4,2,2,1,1,3,3],[7,1,3,3,1,1,2,2],[9,5,1,1,2,2,1,1])[kind%3]
    return [F(x,sum(w)) for x in w]
def density(z,m,i): return weights(i)[mul(inv(m),z)]
def law_string(ms,ks):
    p=[F(i==0) for i in G]
    for m,k in zip(ms,ks):
        p=conv(p,[density(z,m,k) for z in G])
    return p
assert all(mul(inv(x),x)==0 for x in G)
raws=list(product(G,repeat=3)); tests=0; qlaws=[]
for u in range(3):
    # input modes and middle edge traversed backwards; central inversion transforms
    # a stored oriented edge into the same kernel with inverse mode.
    ms=[(2+u)%8,inv((4+u)%8),(6+u)%8]
    ks=[u,u+1,u+2]; Q=law_string(ms,ks); assert sum(Q)==1
    central=law_string([0]*3,ks)
    assert Q==[central[mul(inv(prodgr(ms)),z)] for z in G]
    for z in G: assert density(inv(z),inv(ms[1]),ks[1])==density(z,ms[1],ks[1])
    tab=[[[density(z,m,k) for z in G] for m in G] for k in ks]
    gauge_modes=[(mul(ms[0],inv(a)),mul(mul(a,ms[1]),inv(b)),mul(b,ms[2])) for a,b in product(G,repeat=2)]
    for x,y,z in raws:
        held=sum(tab[0][i][x]*tab[1][j][y]*tab[2][k][z] for i,j,k in gauge_modes)/64
        assert held==Q[prodgr((x,y,z))]/64
        tests+=1
    qlaws.append(Q)
# Arbitrary gauge-invariant signed marks include a zero-vacuum sector with nonzero mark.
w=(F(14,16),F(1,16),F(1,16)); p=(1,-1,0); n=(1,-2,3); signed_tests=0
for y in range(3):
    tilt=tuple(F(2+((y+u)%3),9) for u in range(3))
    ww=[w[u]*tilt[u] for u in range(3)]; t=sum(ww); ww=[x/t for x in ww]
    B=3
    a=sum(ww[u]*n[u] for u in range(3)); b=sum(ww[u]*p[u] for u in range(3))
    for L in (6,12):
        QL=[law_string([(2*i+u)%8 for i in range(L)],[(u+i)%3 for i in range(L)]) for u in range(3)]
        d=max(abs(8*v-1) for q in QL for v in q)
        for z in G:
            aa=sum(ww[u]*8*QL[u][z]*n[u] for u in range(3)); bb=sum(ww[u]*8*QL[u][z]*p[u] for u in range(3))
            assert b>=F(1,2) and bb>=F(1,2) and abs(aa-a)<=B*d and abs(bb-b)<=d
            assert abs(aa/bb-a/b)<=6*B*d
            signed_tests+=1
# A fixed fine collar does factor, but mixing it returns the covariance of collar means.
collar_tests=0
for prog in ((1,2,3),(2,5,7),(5,3,1)):
    for v in range(4):
        rows=[(s,x,y,F(prog[s]*(2+s+x)*(3+abs(s-y))*(1+(v%2)*x)*(1+(v//2)*y)))
              for s,x,y in product(range(3),range(2),range(2))]
        z=sum(w for s,x,y,w in rows); rows=[(s,x,y,w/z) for s,x,y,w in rows]
        m=[sum(w for j,x,y,w in rows if j==s) for s in range(3)]
        X=[sum(x*w for j,x,y,w in rows if j==s)/m[s] for s in range(3)]
        Y=[sum(y*w for j,x,y,w in rows if j==s)/m[s] for s in range(3)]
        XY=[sum(x*y*w for j,x,y,w in rows if j==s)/m[s] for s in range(3)]
        assert all(X[s]*Y[s]==XY[s] for s in range(3))
        E=lambda f:sum(w*f(x,y) for s,x,y,w in rows)
        cov=E(lambda x,y:x*y)-E(lambda x,y:x)*E(lambda x,y:y)
        assert cov==sum(m[s]*(X[s]-E(lambda x,y:x))*(Y[s]-E(lambda x,y:y)) for s in range(3))
        assert cov!=0
        collar_tests+=1
print(f'PASS: {tests} Q8 raw-string Haar-orbit fibers (heterogeneous translated central kernels, reversed edge), '
      f'{signed_tests} rare signed/vanishing-vacuum marked channel jets; {collar_tests} true collar covariance mixtures.')

# Sparse quotient pinning with additional correlated remote data: conditional
# centered variance responds only through a bounded relative likelihood.
remote_tests=0
for L in (5,9,15):
    pri=(F(1,3),F(1,4),F(5,12)); q=(F(-2),F(0),F(3,2)); H=max(map(abs,q))
    qr=[law_string([(2*i+u)%8 for i in range(L)],[(u+i)%3 for i in range(L)]) for u in range(3)]
    d=max(abs(8*p-1) for qi in qr for p in qi); assert d<=F(1,4)
    R=[[F(1+((u+y)%3),6) for y in range(3)] for u in range(3)]
    mean=lambda z:sum(z[i]*q[i] for i in range(3))/sum(z)
    m=mean(pri)
    pr=[sum(pri[u]*R[u][y] for u in range(3)) for y in range(3)]
    M=[mean([pri[u]*R[u][y] for u in range(3)]) for y in range(3)]
    v=sum(pr[y]*(M[y]-m)**2 for y in range(3))
    for z in G:
        ll=[8*qr[u][z] for u in range(3)]; w=[pri[u]*ll[u] for u in range(3)]
        rn=[a/sum(w) for a in ll]; w=[a/sum(w) for a in w]
        assert max(abs(a-1) for a in rn)<=3*d
        assert sum(pri[u]*rn[u]**2 for u in range(3))<=1+9*d*d
        mz=mean(w)
        pz=[sum(w[u]*R[u][y] for u in range(3)) for y in range(3)]
        mzr=[mean([w[u]*R[u][y] for u in range(3)]) for y in range(3)]
        assert max(abs(mzr[y]-M[y]) for y in range(3))<=3*d*H
        assert abs(mz-m)<=3*d*H
        assert max(pz[y]/pr[y] for y in range(3))<=(1+d)/(1-d)
        vz=sum(pz[y]*(mzr[y]-mz)**2 for y in range(3))
        assert vz<=(1+d)/(1-d)*v+24*H*H*d
        remote_tests+=1
print(f'PASS: {remote_tests} exact likelihood-ratio, chi-square and remote scalar response projections at sparse quotient pins.')
