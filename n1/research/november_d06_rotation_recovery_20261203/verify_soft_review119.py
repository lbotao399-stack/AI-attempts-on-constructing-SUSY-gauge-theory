"""Independent R119 audit: rational torus operator/full positive-transfer trace.
No Wilson simulation; no float/complex numerics. Run with python3 -I -B.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter

N=96
times=range(N)
C=Counter()
def pair(a,b):return sum(x*y for x,y in zip(a,b))
def agree(s,a,b):
    assert a==b,(s,a,b)
    C[s]+=1
# Frequency 0,±pi/2,pi exactly retained, soft 1/3 response at ±2pi/3;
# every kernel entry in Q; sines/cosines of pi/2 rational too.
kernel=lambda d:F(1+(-1)**(d%2)+(2,0,-2,0)[d%4],N)+F((2,-1,-1)[d%3],3*N)
def T(x):return [sum(kernel(t-j)*v for j,v in enumerate(x) if v) for t in times]
def M(x):return [(1-e)*v for e,v in zip(E,x)]
def Vadd(x,y):return [a+b for a,b in zip(x,y)]
E=[1 if min(t,N-t)<=1 else F(2,3) if min(t,N-t)==2 else F(1,6) if min(t,N-t)==3 else 0 for t in times]
I=[s for s in times if E[s]]
assert max(sum(abs(E[s]*kernel(s-j)) for s in I) for j in times)<F(1,2)
def gauss(A,b):
    A=[list(map(F,row))+[F(z)] for row,z in zip(A,b)]
    for j in range(len(A)):
        p=next(i for i in range(j,len(A)) if A[i][j])
        A[j],A[p]=A[p],A[j]
        A[j]=[x/A[j][j] for x in A[j]]
        for i in range(len(A)):
            if i!=j:A[i]=[x-A[i][j]*z for x,z in zip(A[i],A[j])]
    return [row[-1] for row in A]
def P(x):
    # Solve u=x+ETu using ONLY collar site unknowns, not frequency resolvent.
    outside=x[:]
    for s in I:outside[s]=0
    v=T(outside)
    inside=gauss([[int(s==r)-E[s]*kernel(s-r) for r in I] for s in I],
                 [x[s]+E[s]*v[s] for s in I])
    u=outside[:]
    for s,us in zip(I,inside):u[s]=us
    tu=T(u)
    for t in times:agree("site resolvent",u[t],x[t]+E[t]*tu[t])
    return M(tu)
def dots(x,fs):return [pair(x,z) for z in fs]
carriers=[[1]*N,[(1,0,-1,0)[t%4] for t in times],[(0,1,0,-1)[t%4] for t in times],[(-1)**t for t in times]]
raw=[(t*t+17*t+3)%29-14 for t in times];sep=[x if min(t,N-t)>1 else 0 for t,x in enumerate(raw)]
tests=carriers+[raw,sep]; ps=list(map(P,tests))
for x,p in zip(tests,ps):
    agree("true Fourier matching",dots(x,carriers),dots(p,carriers))
    agree("clock cut",p[:2]+p[-1:], [0]*3)
Q=lambda x,p:[a-b for a,b in zip(x,p)]
src=[sep,raw,raw,raw];psrc=[ps[-1],ps[-2],ps[-2],ps[-2]]
# Non-product initial chart masks are sums of products of deltas; the
# selected input here tests rerouting itself; the identities are linear.
for bits in product((False, True),repeat=4):
    if not any(bits):continue
    clk=0 if any(bits[1:]) else 1
    vs=[Q(x,p) if b else p for b,p,x in zip(bits,psrc,src)]
    agree("oriented chart support",vs[clk][:2]+vs[clk][-1:],[0]*3)
    hits=[j for j,b in enumerate(bits) if j!=clk and b]
    assert hits
    for h in hits:agree("routed transverse rows",dots(vs[h],carriers),[0]*4)

# True finite positive transfer toy with degenerate levels and nonsymmetric
# ordered mixed words. Compare trace vs oriented reflected-square purchase.
lam=[F(1),F(3,4),F(3,4),F(1,8)]
S=[[2,-1,3,4],[1,2,1,-3],[3,4,-2,1],[1,-4,1,0]]
B=[[-1,2,1,7],[-3,1,5,-2],[6,2,3,1],[-3,2,-1,9]]
Z=sum(x**N for x in lam);t0=1
rows=list(product(range(4),repeat=2))
# Sum ordered ties as in the full trace, with a single orientation per ordered entry.
def data(i,j):
    f=lam[i]>=lam[j]
    top=max(lam[i],lam[j]);q=min(lam[i],lam[j])/top
    return (f,q,top**N/Z,S[i][j],B[j][i])
for t in (t0+1,3,8,N//2,N-4,N-2):
    exact=sum(lam[i]**(N-t)*lam[j]**t*S[i][j]*B[j][i] for i,j in rows)/Z
    explicit=sum(w*a*b*q**(t if f else N-t) for f,q,w,a,b in (data(*v) for v in rows))
    agree("direct transfer both orientations",explicit,exact)
for n,mask in enumerate((rows,rows[::2],rows[1::3],[ij for ij in rows if ij[0]!=ij[1]],[ij for ij in rows if ij[0]<ij[1]])):
    for fwd,src in product((False,True),ps[1:4]):
        sub=[row for row in (data(*v) for v in mask) if row[0]==fwd]
        arc=lambda t: t if fwd else N-t
        direct=sum(sum(w*a*b*q**arc(t) for f,q,w,a,b in sub)*src[t] for t in times)
        factor=lambda q:sum(c*q**(arc(t)-t0) for t,c in enumerate(src) if c)
        grouped=sum(w*a*b*q**t0*factor(q) for f,q,w,a,b in sub)
        agree("signed masked thermal transfer",direct,grouped)
        M0=max([abs(factor(q)) for f,q,w,a,b in sub]+[0])
        A0=sum(w*q**t0*a*a for f,q,w,a,b in sub);B0=sum(w*q**t0*b*b for f,q,w,a,b in sub)
        assert direct**2<=M0**2*A0*B0
        C["actual reflected two-square price"]+=1
        for f,q,w,a,b in sub:
            if q==1: agree("equal-gap zero",factor(q),0)
# Exact finite-L analogue of density of thermal moments: powers of y separate
# distinct y=q^t; solving for arbitrary retained coefficient is incompatible
# with all Laplace moments vanishing (condition number not controlled here).
for m in range(2,11):
    ys=[F(7,8)**t for t in range(m)]
    # dual polynomial reproduces an oscillatory character at these sites
    A=[[y**n for n in range(m)] for y in ys]
    vals=[(1,0,-1,0)[t%4] for t in range(m)]
    co=gauss(A,vals)
    for row,z in zip(A,vals):agree("fixed-volume Vandermonde diagnostic",pair(row,co),z)
print('PASS:',dict(C))
