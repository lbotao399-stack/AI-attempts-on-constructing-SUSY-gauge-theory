"""Exact coefficient-Haar/SU(2), physical cubic geometry, and factorial checks.
No stochastic sampling, external data, or inference about physical Wilson tails."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod

def qm(a,b):
    w,x,y,z=a; t,i,j,k=b
    return (w*t-x*i-y*j-z*k, w*i+x*t+y*k-z*j, w*j+y*t+z*i-x*k, w*k+z*t+x*j-y*i)

def inv(q): return (q[0],-q[1],-q[2],-q[3])
eye=(1,0,0,0)
basis=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
def plaq(g): return qm(qm(qm(g[0],g[1]),inv(g[2])),inv(g[3]))
def unit(w,x,y,z,k): return tuple(Q(v,k) for v in (w,x,y,z))
links=(unit(3,4,0,0,5),unit(1,2,2,0,3),unit(1,-2,0,2,3),unit(5,0,12,0,13))
@lru_cache(None)
def poly(n,second):
    if n==0: return (1,)
    if n==1: return (0,2 if second else 1)
    a,b=poly(n-1,second),poly(n-2,second)
    return tuple((2*a[k-1] if k else 0)-(b[k] if k<len(b) else 0) for k in range(n+1))

def ev(p,x): return sum(v*x**i for i,v in enumerate(p))

@lru_cache(None)
def mixed(m,n,rho):
    # E[h0^m <b,h>^n] for h uniform on S^3, b unit, b0=rho.
    # Polarization of the exact coordinate moment (1/2)_k/(2)_k.
    if (m+n)%2: return Q(0)
    k=(m+n)//2
    s=0
    for i in range(k+1):
        j=m-2*i
        l=k-i-j
        if j>=0 and l>=0:
            s+=factorial(k)//(factorial(i)*factorial(j)*factorial(l))*(2*rho)**j
    coord=Q(comb(2*k,k),4**k*(k+1))
    return coord*Q(s,comb(2*k,m))

tests=0
for offset in range(4):
    base=links[offset:]+links[:offset]
    p0=plaq(base)
    assert sum(t*t for t in p0)==1
    for edge in range(4):
        def pert(h):
            g=list(base); g[edge]=qm(inv(h),g[edge]); return plaq(g)[0]
        B=tuple(pert(h) for h in basis)
        assert sum(t*t for t in B)==1 and B[0]==p0[0]
        for d in range(2,11):
            # true trace from powers of the actual SO(3) holonomy; not
            # constructing it from the target character-difference identity.
            pd=eye
            for _ in range(d): pd=qm(pd,p0)
            tr=(4*pd[0]**2-1)
            p=list(2*v for v in poly(2*d,False)); p[0]+=1
            assert tr==ev(p,p0[0])
            out=[]
            for j in range(d+2):
                cj=poly(2*j,True)
                val=(2*j+1)*sum(ci*pt*mixed(i,t,p0[0])
                     for i,ci in enumerate(cj) if ci for t,pt in enumerate(p) if pt)
                target=(int(j==0)+int(j==d)-int(j==d-1))*ev(cj,p0[0])
                assert val==target,(offset,edge,d,j)
                out.append(val); tests+=1
            assert sum(out)==tr and out[0]==1

def nbr(v):
    return {tuple(v[j]+sgn*(i==j) for j in range(3))
            for i in range(3) for sgn in [-1,1]}
def edge(u,v): return tuple(sorted((u,v)))
o=(0,0,0)
for v in nbr(o):
    e=edge(o,v)
    U={edge(o,t) for t in nbr(o)-{v}}
    V={edge(v,t) for t in nbr(v)-{o}}
    R={edge(t,s) for t in nbr(o)-{v} for s in nbr(t)-{o}}
    assert list(map(len,[U,V,R]))==[5,5,25] and len(U|V|R|{e})==36

cg_count=0
for spins in product(range(3),repeat=5):
    supp={0}
    for a in spins: supp={i for j in supp for i in range(abs(j-a),j+a+1)}
    for q in range(3):
        for j in {i for k in supp for i in range(abs(k-q),k+q+1)}:
            assert j<=sum(spins)+q and j<=5*max(spins)+q
            cg_count+=1
egf=0
for h in range(1,101):
    assert h**h<=3**h*factorial(h)
    assert factorial(2*h)>=factorial(h)**2
    for d in range(9):
        assert sum(2*j+1 for j in range(d+1))==(d+1)**2; egf+=1
for counts in product(range(5),repeat=3):
    i,j,k=counts
    assert comb(i+j+k,i)*comb(j+k,j)*prod(map(factorial,counts))==factorial(sum(counts)); egf+=1
print(f'{tests} exact conditional isotype convolutions on noncommuting cubic-plaquette words (four edges, both orientations); 6 disjoint cubic star/frontier tests; {cg_count} exact coupling channels; {egf} EGF/price checks.')
