#!/usr/bin/env python3
"""Exact finite algebra and fixtures for R117 anchored rational Hessian.
No floating-point evidence, no simulation of the continuum/thermal analytic estimate.
"""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import factorial
from collections import defaultdict
import random
import sympy as sp

# Original all-AP noncommuting adjoint links: actual integer orthogonal SO(3)
# rotations and rational rotations of a unit quaternion. Path sums over
# nonbacktracking steps are computed independently of the recurrence.
I3=tuple(Q(i==j) for i in range(3) for j in range(3))
Z3=tuple(Q(0) for _ in I3)
def mm(A,B): return tuple(sum(A[3*i+k]*B[3*k+j] for k in range(3)) for i in range(3) for j in range(3))
def tr(A): return tuple(A[3*j+i] for i in range(3) for j in range(3))
def add(A,B): return tuple(a+b for a,b in zip(A,B))
def sc(a,A): return tuple(a*x for x in A)
def rot(q):
    a,b,c,d=q
    return (1-2*(c*c+d*d),2*(b*c-a*d),2*(b*d+a*c),
            2*(b*c+a*d),1-2*(b*b+d*d),2*(c*d-a*b),
            2*(b*d-a*c),2*(c*d+a*b),1-2*(b*b+c*c))
rots=[I3,rot((Q(1,2),)*4)]
rots.extend(rot(tuple(Q(3,5) if k==0 else Q(sign*4,5) if k==i else Q(0)
                      for k in range(4))) for i in (1,2,3) for sign in [-1,1])
assert all(mm(a,tr(a))==I3 for a in rots)
rng=random.Random(117)
dirs=tuple((i,sign) for i in range(3) for sign in (-1,1))
def shift(x,d,N):
    i,sign=d; y=list(x); y[i]=(y[i]+sign)%N; return tuple(y)
def rev(d):return d[0],-d[1]
def edge(x,d,N):
    i,sign=d
    return ((x,i) if sign==1 else (shift(x,d,N),i))
def matstep(x,d,links,N):
    e=edge(x,d,N); g=links[e]
    return g if d[1]==1 else tr(g)
def incr(dic,key,val): dic[key]=add(dic.get(key,Z3),val)
def row_state_sum(states):
    dic={}
    for (x,_),U in states.items():incr(dic,x,U)
    return dic
def step_states(states,links,N):
    new={}
    for (x,last),U in states.items():
        for d in dirs:
            if last is not None and d==rev(last):continue
            incr(new,(shift(x,d,N),d),mm(U,matstep(x,d,links,N)))
    return new
def step_row(row,links,N):
    dic={}
    for x,U in row.items():
        for d in dirs:incr(dic,shift(x,d,N),mm(U,matstep(x,d,links,N)))
    return dic
def row_sub(row,other,k):
    return {x:add(row.get(x,Z3),sc(-k,other.get(x,Z3))) for x in row.keys()|other.keys()}
def eqrows(a,b):
    return all(a.get(x,Z3)==b.get(x,Z3) for x in a.keys()|b.keys())

nbtests=0
for N in (4,6):
    links={(x,i):sc(-1 if x[i]==N-1 else 1,rng.choice(rots))
           for x in product(range(N),repeat=3) for i in range(3)}
    for x in ((0,0,0),(N-1,0,N-1)):
        states={(x,None):I3}; levels=[{x:I3}]
        for l in range(1,6):
            states=step_states(states,links,N); direct=row_state_sum(states)
            via=step_row(levels[-1],links,N)
            if l>=2:via=row_sub(via,levels[-2],6 if l==2 else 5)
            assert eqrows(direct,via),("NB recurrence",N,x,l)
            nbtests+=len(set(direct)|set(via)); levels.append(direct)

# Return counts for a specified stored unoriented edge on bipartite tori,
# containing repeated revisits (do not require them to be first returns).
returntests=0
q=Q(18,125)
Rq=(5*q)**4/(25*(1-5*q))
assert 13*Rq<1
for N in (4,6,8):
    for x,d0 in [((0,0,0),(0,1)),((N-1,0,N-1),(2,1))]:
        e=edge(x,d0,N); states={(shift(x,d0,N),d0):1}
        partial=Q(0)
        for k in range(1,13):
            new=defaultdict(int); returns=0
            for (u,last),v in states.items():
                for d in dirs:
                    if d==rev(last):continue
                    if edge(u,d,N)==e:returns+=v
                    new[(shift(u,d,N),d)]+=v
            assert returns==0 if k<4 else returns<=5**(k-2)
            partial+=returns*q**k
            assert partial<=Rq
            returntests+=1; states=new

# Exact scalar budget and Bessel leading coefficient recursion.
assert Q(1,8) < Q(7,50)/(1+5*Q(7,50)**2)
assert Q(1,2)+Q(9,25)/(24*(1-Q(9,25)/30))<Q(52,100)
assert 1+Q(1,2)*Q(52,100)*(2/Q(95,100))**2<Q(22,10)
assert Q(22,10)*Q(111,100)<Q(5,2)
assert Q(11,10)/4<Q(28,100)
assert 2*Q(11,10)*Q(6,17)>Q(3,4)
# Upper Taylor bound e^(5/2)<13, exact tail ratio for terms from k=12.
xs=Q(5,2)
exp_bound=sum(xs**k/factorial(k) for k in range(12))
exp_bound+=xs**12/factorial(12)/(1-xs/13)
assert exp_bound<13
besseltests=0
# formal coefficients r=I_(n+1)/I_n, odd powers; denominator leading factors removed.
for n in range(1,41):
    nn=5
    I=[Q(factorial(n),4**k*factorial(k)*factorial(n+k)) for k in range(nn)]
    J=[Q(factorial(n),2*4**k*factorial(k)*factorial(n+1+k)) for k in range(nn)]
    R=[]
    for k in range(nn):R.append(J[k]-sum(I[t]*R[k-t] for t in range(1,k+1)))
    assert R[0]==Q(1,2*(n+1))
    assert R[1]==-Q(1,8*(n+1)**2*(n+2))
    assert R[1]>-Q(1,8*(n+1)**3)
    for k in range(nn):
        # coefficient β^(2k) in r'=1−(2n+1)r/β−r²
        rhs=int(k==0)-(2*n+1)*R[k]-sum(R[i]*R[k-1-i] for i in range(k))
        assert (2*k+1)*R[k]==rhs
        besseltests+=1
    for j2 in range(20):
        for d in range(5):
            exp_sum=sum(Q(i+1) for i in range(j2+1,j2+2*d+1))
            j=Q(j2,2)
            assert exp_sum==4*j*d+2*d*d+3*d
            besseltests+=1
chartests=0
for j2 in range(1,401):
    j=Q(j2,2); ms=[-j+k for k in range(j2+1)]
    assert sum(m*m for m in ms)/len(ms)==j*(j+1)/3
    for delta in (Q(1,2),Q(1,20)):
        count=sum(m>=(1-delta)*j for m in ms)
        assert Q(count,len(ms))>=delta/4
        chartests+=1

# Finite full Gaussian Fock derivative with independently computed wedge
# minors and 2-variable nilpotent jets (s²=t²=0). No inverse B approximations.
def jm(A): return (A,sp.zeros(*A.shape),sp.zeros(*A.shape),sp.zeros(*A.shape))
def jadd(A,B):return tuple(a+b for a,b in zip(A,B))
def jsc(c,A):return tuple(c*a for a in A)
def jmul(A,B):
    zero=A[0]*B[0]*0; out=[]
    for k in range(4):
        out.append(sum((A[i]*B[j] for i in range(4) for j in range(4)
                       if not (i&j) and i|j==k),zero))
    return tuple(out)
def jinv(A):
    B=A[0].inv()
    DS=-B*A[1]*B; DT=-B*A[2]*B
    DST=B*A[1]*B*A[2]*B+B*A[2]*B*A[1]*B-B*A[3]*B
    return B,DS,DT,DST
def jentry(A,i,j):return tuple(sp.Matrix([[a[i,j]]]) for a in A)
def jdet(A):
    dim=A[0].rows; out=jm(sp.zeros(1,1))
    for p in permutations(range(dim)):
        s=(-1)**sum(p[i]>p[j] for i in range(dim) for j in range(i+1,dim))
        term=jm(sp.eye(1)*s)
        for i,j in enumerate(p):term=jmul(term,jentry(A,i,j))
        out=jadd(out,term)
    return out
def jGamma(A):
    n=A[0].rows; dim=1<<n
    out=tuple(sp.zeros(dim) for _ in range(4))
    occ=[[i for i in range(n) if x>>i&1] for x in range(dim)]
    for x,y in product(range(dim),repeat=2):
        if len(occ[x])!=len(occ[y]): continue
        if not occ[x]:out[0][0,0]=1; continue
        det=jdet(tuple(a.extract(occ[x],occ[y]) for a in A))
        for k in range(4):out[k][x,y]=det[k][0,0]
    return out

def annih(n,i):
    dim=1<<n; M=sp.zeros(dim)
    for m in range(dim):
        if m>>i&1:
            M[m^(1<<i),m]=(-1)**((m&((1<<i)-1)).bit_count())
    return M
def dg(M,cs):
    n=len(cs); d=cs[0].rows
    return sum((M[i,j]*cs[i].T*cs[j] for i,j in product(range(n),repeat=2)),sp.zeros(d))
def pair(M,cs,r,creation=False):
    n=len(cs); d=cs[0].rows
    P=-sum((M[i,j]*cs[i]*cs[j] for i,j in product(range(n),repeat=2)),sp.zeros(d))/(2*r)
    return P.T if creation else P

def jleftpair(A,cs,r):
    n=len(cs); d=cs[0].rows
    P=tuple(pair(a,cs,r) for a in A)
    out=jm(sp.eye(d)); power=out
    for k in range(1,n//2+1):
        power=jmul(power,P);out=jadd(out,jsc(sp.Rational(1,factorial(k)),power))
    return out

gausstests=0
for n in (2,3,4):
    cs=[annih(n,i) for i in range(n)]; dim=1<<n; r=sp.Rational(1,4)
    diag=sp.diag(*([sp.Rational(1,10)]*n))
    def symmetric(seed):
        rng=random.Random(seed)
        M=sp.Matrix(n,n,lambda i,j:sp.Rational(rng.randrange(-2,3),29))
        return (M+M.T)/2
    def anti(seed):
        M=symmetric(seed)
        # independent antisymmetric sparse fixture
        return sp.Matrix(n,n,lambda i,j:M[i,j]*(1 if i<j else -1 if i>j else 0))
    for seed in (5,7):
        B0=sp.eye(n)+symmetric(seed); B=(B0,symmetric(seed+1),symmetric(seed+2),symmetric(seed+3))
        A=tuple(anti(seed+q) for q in range(4))
        invB=jinv(B)
        assert jmul(B,invB)==jm(sp.eye(n));gausstests+=1
        M=jsc(r,invB); gm=jGamma(M)
        L=jleftpair(A,cs,r); LT=tuple(a.T for a in L)
        det=jdet(B);detI=tuple(sp.eye(dim)*v[0,0] for v in det)
        F=jmul(jmul(jmul(L,detI),gm),LT)
        F0=F[0]; Finv=F0.inv();L0=L[0]; Li=L0.inv(); gm0=gm[0];gmi=gm0.inv()
        for ind in (1,2):
            explicit=(sp.trace(invB[0]*B[ind])*sp.eye(dim)
                      +pair(A[ind],cs,r)
                      +L0*dg(-invB[0]*B[ind],cs)*Li
                      +L0*gm0*pair(A[ind],cs,r,creation=True)*gmi*Li)
            assert explicit==F[ind]*Finv, (n,seed,ind,"left logarithmic derivative")
            gausstests+=1
            assert gm[ind]*gmi==dg(M[ind]*M[0].inv(),cs);gausstests+=1
        # Independent coefficient of derivative of F_E F^-1 from jet multiplication.
        FY=(F[2],F[3],sp.zeros(dim),sp.zeros(dim))
        DElog=jmul(FY,jinv(F))[1]
        assert F[3]*Finv==DElog+(F[2]*Finv)*(F[1]*Finv);gausstests+=1
        for i in range(n):
            u=cs[i].T+sum((A[0][i,j]/r*cs[j] for j in range(n)),sp.zeros(dim))
            assert L0*cs[i].T*Li==u;gausstests+=1

print("R117 exact finite checks passed:",nbtests,"signed noncommuting NB row coefficients,",returntests,
      "revisit counts,",besseltests,"Bessel formal/shift coefficients,",chartests,
      "magnetic-state fraction bounds,",gausstests,"full Gaussian/CAR jets; rational budgets.")
