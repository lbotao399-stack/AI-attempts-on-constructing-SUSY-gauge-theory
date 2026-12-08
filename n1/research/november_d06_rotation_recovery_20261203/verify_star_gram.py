"""Exact finite outward-star graph, Wilson endpoint derivatives, source pairing."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from sympy import Matrix, eye, I, zeros, diag, expand

rng=Random(832026)
counts=dict(graph_entries=0,eigenvectors=0,rayleigh=0,orientations=0,
            mixed=0,diagonal=0,cross_color=0,physical_inverse=0,
            hs=0,weighted=0,incidence=0)
# Pair index 2*mu + sign index; neighbor opposite is i xor 1.
L=Matrix(8,8,lambda i,j:6 if i==j else -1 if i//2!=j//2 else 0)
S=Matrix(8,8,lambda i,j:int(j==(i^1)))
J=Matrix(8,8,lambda i,j:1)
assert L==7*eye(8)+S-J
counts['graph_entries']+=64
vecs=[(Matrix([1]*8),0)]
for mu in range(4):
    a=[0]*8;a[2*mu]=1;a[2*mu+1]=-1
    vecs.append((Matrix(a),6))
for mu in range(3):
    a=[0]*8;a[2*mu]=a[2*mu+1]=1;a[6]=a[7]=-1
    vecs.append((Matrix(a),8))
V=Matrix.hstack(*(v for v,d in vecs))
assert V.det()!=0 and L.charpoly().as_expr().expand()==(L.charpoly().gen*(L.charpoly().gen-6)**4*(L.charpoly().gen-8)**3).expand()
for v,d in vecs:
    assert L*v==d*v
    counts['eigenvectors']+=1
edges=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
assert len(edges)==24
for _ in range(300):
    v=Matrix([rng.randrange(-4,5) for _ in range(8)])
    e=sum((v[i]-v[j])**2 for i,j in edges)
    assert (v.T*L*v)[0]==e
    m=sum(v)/8; w=v-Matrix([m]*8)
    assert 6*(w.T*w)[0]<=e<=8*(w.T*w)[0]
    counts['rayleigh']+=1
# SU2 rational quaternion convention e_a=-i sigma_a.
Q0=(F(0),)*4; Q1=(F(1),F(0),F(0),F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,s): return tuple(s*x for x in a)
def conj(a): return a[0],-a[1],-a[2],-a[3]
def mul(a,b):
    w,x,y,z=a; t,u,v,s=b
    return (w*t-x*u-y*v-z*s,w*u+x*t+y*s-z*v,
            w*v-x*s+y*t+z*u,w*s+x*v-y*u+z*t)
def tr(a):return 2*a[0]
def unit():
    r=[F(rng.randrange(-5,6),rng.randrange(1,8)) for _ in range(3)]
    q=sum(x*x for x in r)
    a=( (1-q)/(1+q), *(2*x/(1+q) for x in r))
    assert mul(a,conj(a))==Q1
    return a
T=[tuple(F(1,2) if j==i+1 else F(0) for j in range(4)) for i in range(3)]
for t in T: assert mul(t,t)==scale(Q1,F(-1,4))
# Actual outward plaquette-boundary pair. Physical negative-edge variation
# right multiplies U by exp(-sT), so outward-oriented derivative is T U_out.
for i,j in edges:
    for _ in range(12):
        a,mid1,mid2,b=unit(),unit(),unit(),unit()
        phys_a=a if i%2==0 else conj(a)
        phys_b=b if j%2==0 else conj(b)
        middle=mul(mid1,mid2)
        P=mul(mul(a,middle),conj(b))
        counts['orientations']+=1
        for k,t in enumerate(T):
            # derivative on the outward edge and its second derivative,
            # obtained from the positive-orientation physical variable.
            for out,phys,e in ((a,phys_a,i),(b,phys_b,j)):
                p1=mul(t,phys) if e%2==0 else scale(mul(phys,t),-1)
                p2=mul(mul(t,t),phys) if e%2==0 else mul(phys,mul(t,t))
                o1=p1 if e%2==0 else conj(p1)
                o2=p2 if e%2==0 else conj(p2)
                assert o1==mul(t,out) and o2==mul(mul(t,t),out)
                counts['physical_inverse']+=1
            d_a=mul(t,a); dd_a=mul(mul(t,t),a)
            d_b=mul(t,b); dd_b=mul(mul(t,t),b)
            d2_a=tr(mul(mul(dd_a,middle),conj(b)))
            d2_b=tr(mul(mul(a,middle),conj(dd_b)))
            mixed=tr(mul(mul(d_a,middle),conj(d_b)))
            assert mixed==-tr(mul(mul(t,P),t))==tr(P)/4
            assert d2_a==d2_b==-tr(P)/4
            counts['mixed']+=1
            counts['diagonal']+=2
            for h,s in enumerate(T):
                ab=-tr(mul(mul(t,P),s))
                ba=-tr(mul(mul(s,P),t))
                assert ab+ba==(tr(P)/2 if k==h else 0)
                counts['cross_color']+=1

# Exact Gaussian-rational (real, imaginary) pairs avoid symbolic simplification.
def cadd(a,b):return a[0]+b[0],a[1]+b[1]
def cmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cconj(a):return a[0],-a[1]
def csum(xs):
    s=(F(0),F(0))
    for x in xs:s=cadd(s,x)
    return s
def matmul(A,B):
    n=len(A)
    return [[csum(cmul(A[i][k],B[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
def chain(*args):
    A=args[0]
    for B in args[1:]:A=matmul(A,B)
    return A
def randmat(n):
    return [[(F(rng.randrange(-3,4),rng.randrange(1,5)),
              F(rng.randrange(-3,4),rng.randrange(1,5))) for j in range(n)] for i in range(n)]
def adj(M):return [[cconj(M[j][i]) for j in range(len(M))] for i in range(len(M))]
for n in (2,3,4,5):
    for _ in range(40):
        G=randmat(n); H=randmat(n)
        W=chain(G,H,G)
        hs=sum(w[0]**2+w[1]**2 for row in W for w in row)
        A=chain(adj(H),adj(G),G,H,G,adj(G))
        trace=csum(A[i][i] for i in range(n))
        assert trace==(hs,0) and hs>=0
        counts['hs']+=1
        a=[F(rng.randrange(-10,11),rng.randrange(1,8)) for i in range(n*n)]
        b=[F(rng.randrange(-10,11),rng.randrange(1,8)) for i in range(n*n)]
        u=[F(rng.randrange(0,11),rng.randrange(1,8)) for i in range(n*n)]
        s=sum(w*x*y for w,x,y in zip(u,a,b))
        aa=sum(w*x*x for w,x in zip(u,a));bb=sum(w*y*y for w,y in zip(u,b))
        assert s*s<=aa*bb and 2*s<=aa+bb
        counts['weighted']+=1
# Outward link support incidence: each 4D plaquette meets four root stars,
# and every site star has 24 perpendicular unordered oriented edge pairs.
for N in (3,4,5):
    sites=list(product(range(N),repeat=4))
    def step(x,d,s=1):
        y=list(x); y[d]=(x[d]+s)%N; return tuple(y)
    visits={}
    for root in sites:
        for i,j in edges:
            mu,nu=i//2,j//2
            a,b=1-2*(i%2),1-2*(j%2)
            corner=root
            if a<0:corner=step(corner,mu,-1)
            if b<0:corner=step(corner,nu,-1)
            key=corner,mu,nu
            visits[key]=visits.get(key,0)+1
    assert len(visits)==6*N**4 and set(visits.values())=={4}
    counts['incidence']+=len(visits)
print('PASS exact outward-star Fisher algebra:',counts)

# Independent root exact center-pivot conditional factorization on a genuine
# periodic lattice of fundamental center links. Spin-color derivative price
# and true probability lower bound are supplied analytically.
from collections import defaultdict
root_count=dict(pivot_roster=0,center_weight=0,eligibility=0,flip=0,partition=0)
N=4
sites=list(product(range(N),repeat=4))
def step(x,d):
    y=list(x); y[d]=(y[d]+1)%N; return tuple(y)
links=[(x,mu) for x in sites for mu in range(4)]
plaq=[]
incident=defaultdict(set)
for x in sites:
    for mu,nu in combinations(range(4),2):
        edges4=[(x,mu),(step(x,mu),nu),(step(x,nu),mu),(x,nu)]
        j=len(plaq); plaq.append(edges4)
        for e in edges4: incident[e].add(j)
assert all(len(incident[e])==6 for e in links)
piv=[]; occupied=set()
for e in links:
    if occupied.isdisjoint(incident[e]):
        piv.append(e); occupied|=incident[e]
assert 19*len(piv)>=len(links)
assert len(occupied)==6*len(piv)
root_count['pivot_roster']+=2
piv=piv[:8]
chosen=set(piv)
for trial in range(4):
    # actual fundamental center signs, with selected coordinates varied
    held={e:(1 if trial==0 or rng.randrange(4)!=0 else -1) for e in links}
    def char(p,z):
        v=1
        for e in p: v*=z[e]
        return v
    for e in chosen: held[e]=1
    h={e:sum(char(plaq[j],held) for j in incident[e]) for e in piv}
    exts=[j for j,p in enumerate(plaq) if chosen.isdisjoint(p)]
    const=sum(char(plaq[j],held) for j in exts)
    t=F(3,2)
    total=F(0)
    pbad=F(0)
    for sig in product((-1,1),repeat=len(piv)):
        z=held.copy();z.update(dict(zip(piv,sig)))
        energy=sum(1-char(p,z) for p in plaq)
        truth_exp=sum(char(p,z) for p in plaq)
        pred_exp=const+sum(s*h[e] for e,s in zip(piv,sig))
        assert truth_exp==pred_exp
        w=t**(truth_exp-const)
        total+=w;root_count['center_weight']+=1
        assert sum(abs(h[e])<5 for e in piv)<=energy
        root_count['eligibility']+=1
        if abs(h[piv[0]])>=5 and sig[0]*h[piv[0]]<0: pbad+=w
        z[piv[0]]*=-1
        flip=sum(char(p,z) for p in plaq)
        assert t**(flip-truth_exp)==t**(-2*sig[0]*h[piv[0]])
        root_count['flip']+=1
    prod0=F(1)
    for e in piv: prod0*=t**h[e]+t**(-h[e])
    assert total==prod0
    root_count['partition']+=1
    if abs(h[piv[0]])>=5:
        assert pbad/total==1/(1+t**(2*abs(h[piv[0]])))
        assert pbad/total>=1/(1+t**12)
print('PASS root exact center pivot conditional',root_count)
