"""Finite rational and combinatorial checks; no Wilson ensemble is simulated."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod
from bisect import bisect_right

def thermal():
    n=0
    for N in [49,95,127]:
        for b in range(1,(N-3)//8):
            for v in [F(1,10),F(4,5),F(999,1000)]:
                clock=lambda t:v**t+v**(N-t)
                D=b*(clock(1+2*b)-2*clock(1+3*b)+clock(1+4*b))
                Z=sum(map(clock,range(N)))
                k=b*(1-v)/((1+v)*(1-v**N))*(v**(1+2*b)+v**(N-1-4*b))*(1-v**b)**2
                assert D/Z==k and k>0
                n+=1
    return n

def geometry(N=180013,d=2,ell=30000):
    # Sample dense families of fine rows, including rows across the periodic seam.
    def cd(x,y): return min((x-y)%N,(y-x)%N)
    rows={}
    for i in [1,2,3]:
        for row in product([0,1,N//2,N-1],[0,1,N-1],[0,1,N-1]):
            reject={v for (j,s),v in rows.items() if i==j and max(cd(x,y) for x,y in zip(row,s))<=d}
            c=0
            while c in reject: c+=1
            rows[i,row]=c
    tags={key:c for c,key in enumerate(sorted({(i,color) for (i,row),color in rows.items()}))}
    J=10*d*len(tags)
    cuts=[n*N//(N//ell) for n in range(N//ell+1)]
    seen=[]; counts={}
    for (i,row),color in rows.items():
        for k in range(len(cuts)-1):counts[i,row,k]=0
        for cycle in range(N//J):
            s=cycle*J+10*d*tags[i,color]; longitudinal=(s-sum(row))%N
            k=bisect_right(cuts,longitudinal)-1; length=cuts[k+1]-cuts[k]
            if 4*(longitudinal-cuts[k])<length or 4*(longitudinal-cuts[k])>=3*length:continue
            it=iter(row);x=tuple(longitudinal if j==i else next(it) for j in range(4))
            counts[i,row,k]+=1;seen.append((s,x))
    # Close points must have height distance <=4d. Distinct slots are >=10d.
    bys={}
    for s,x in seen: bys.setdefault(s,[]).append(x)
    ss=sorted(bys)
    assert all((v-u)%N>=10*d for u,v in zip(ss,ss[1:]+ss[:1]))
    for xs in bys.values():
        assert all(max(cd(xj,yj) for xj,yj in zip(x,y))>d for j,x in enumerate(xs) for y in xs[:j])
    assert min(counts.values())>=max(1,ell//(5*J))
    return (len(counts),len(seen),min(counts.values()))

def group():
    G=list(permutations(range(3)));n=len(G)
    def mult(a,b):return tuple(a[b[k]] for k in range(3))
    def conv(f,g):
        p={v:F(0) for v in G}
        for a,b in product(G,repeat=2):p[mult(a,b)]+=f[a]*g[b]/n
        return p
    def dens(v):
        return dict(zip(G,[F(n*x,sum(v)) for x in v]))
    f=dens([1,3,2,8,1,2]);g=dens([5,1,1,2,6,4])
    nrm2=lambda q:sum((x-1)**2 for x in q.values())/n
    h=conv(f,g)
    assert max((v-1)**2 for v in h.values())<=nrm2(f)*nrm2(g)
    # Uniform density ratio transfers source means in the presence of W.
    # Distinct held contexts can be arbitrarily correlated with the source.
    eps=F(1,13); prior=[F(1,7),F(3,7),F(2,7),F(1,7)]; Z=[2,-5,9,0]
    den=[1+eps,1-eps,1+eps/2,1-eps/3]
    for ix in [[0,1],[2,3],[0,1,2,3]]:
        m=sum(prior[i]*Z[i] for i in ix)/sum(prior[i] for i in ix)
        p=sum(prior[i]*den[i]*Z[i] for i in ix)/sum(prior[i]*den[i] for i in ix)
        assert abs(p-m)<=2*max(map(abs,Z))*eps/(1-eps)
    return (n,3)

if __name__=='__main__':
    print('PASS: thermal',thermal(),'; dense geometry (paths,pivots,min per path)',geometry(),'; convolution/posteriors',group())
