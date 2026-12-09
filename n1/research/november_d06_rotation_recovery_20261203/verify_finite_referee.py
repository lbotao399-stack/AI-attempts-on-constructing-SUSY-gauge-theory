"""Independent exact finite controls. Not continuum or uniform analytic proof."""
from fractions import Fraction as F
from itertools import product
from math import factorial

def ck(ok):
    assert ok
def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):
    return list(map(list,zip(*a)))
def diff(a,b):
    return [[v-w for v,w in zip(x,y)] for x,y in zip(a,b)]
def ident(n):
    return [[F(int(i==j)) for j in range(n)] for i in range(n)]
def cut3(v):
    d=sum(x*x for x in v)
    return [[F(x*y,d) for y in v] for x in v]
def multfund(c):
    z=[F(0)]*(len(c)+1)
    for k,b in enumerate(c):
        z[k]+=b
        z[k+1]+=b/2
        if k: z[k-1]+=b/2
    return z
def chi(k,x):
    a,b=F(1),x
    for _ in range(k): a,b=b,x*b-a
    return a

counts={}
# SU(2) characters on real trace x, evaluate exact truncation.
cc=0
for b in [F(1,3),F(1),F(5,2),F(7)]:
    c=[F(1)]; acc=[]
    for J in range(25):
        acc+=[F(0)]
        for k,y in enumerate(c): acc[k]+=y*b**J/factorial(J)
        ck(len(acc)==J+1 and all(v>0 for v in acc))
        for x in [F(-2),F(-3,2),F(-1,2),F(0),F(5,4),F(2)]:
            ck(sum(v*chi(k,x) for k,v in enumerate(acc))==sum((b*(1+x/2))**n/factorial(n) for n in range(J+1)))
            cc+=1
        if J:
            # removing highest spins is not a pointwise order: chi_(1/2)(-2)=-2.
            ck(chi(1,F(-2))==-2)
        c=multfund(c)
counts["character evaluations"]=cc
# Certificate for factorial tail numerator via geometric series and rational denominator lower bound.
nt=0
for y in [F(1,2),F(1),F(3,2),F(3),F(4),F(6)]:
    for k in range(10,50):
        if k<=y: continue
        lo=sum(y**n/factorial(n) for n in range(k))
        upper=y**k/factorial(k)/(1-y/(k+1))
        ck(upper/lo <= (3*y/k)**k)
        nt+=1
counts["finite tail certificates"]=nt
# Same-law conditional Gram with NON-independent collars, extra exterior spectator.
collars=0
for A,B,C in [(3,4,5),(2,5,11),(7,9,6)]:
    states=list(product([-1,1],repeat=5))
    def weight(z):
        i,j,b,c,u=z
        return (A+i)*(A+j)*(B+i*b)*(C+j*c)*(4+b*c)*(3+u*b)*(3+u*c)
    Z=sum(map(weight,states))
    def avg(fun): return F(sum(weight(z)*fun(z) for z in states),Z)
    mi,mj=avg(lambda z:z[0]),avg(lambda z:z[1])
    def h0(z): return F(B+A*z[2],A*B+z[2])-mi
    def h1(z): return F(C+A*z[3],A*C+z[3])-mj
    for j,b,c,u in product([-1,1],repeat=4):
        pair=[(i,j,b,c,u) for i in [-1,1]]
        ck(F(sum(weight(z)*z[0] for z in pair),sum(map(weight,pair)))-mi==h0(pair[0]))
        collars+=1
    cov=avg(lambda z:(z[0]-mi)*(z[1]-mj))
    ck(cov==avg(lambda z:h0(z)*h1(z)) and cov!=0)
    phi=[lambda z:F(1,A*B+z[2]),lambda z:F(z[2],A*B+z[2])]
    G=[[avg(lambda z:f(z)*g(z)) for g in phi] for f in phi]
    v=[avg(lambda z:f(z)*(z[0]-mi)) for f in phi]
    det=G[0][0]*G[1][1]-G[0][1]**2
    ck((G[1][1]*v[0]**2-2*G[0][1]*v[0]*v[1]+G[0][0]*v[1]**2)/det==avg(lambda z:h0(z)**2))
counts["all-exterior and Gram cases"]=(collars,3)
# Finite original eigenbasis; P noncommuting with p, A orthogonal; no spectral perturbation step.
rat=hold=0
for vs in [(1,2,3),(2,-1,2),(4,1,-3),(1,1,1)]:
    P=cut3(vs);Id=ident(3);Q=diff(Id,P)
    for z in [F(1,2),F(1,3),F(2,3),F(-3,5),F(2),F(-4,3)]:
        c=(1-z*z)/(1+z*z);s=2*z/(1+z*z)
        A=[[c,s,F(0)],[-s,c,F(0)],[F(0),F(0),F(1)]]
        ck(mm(tr(A),A)==Id)
        qa=mm(Q,A);paq=mm(mm(P,A),Q);err=diff(A,mm(mm(P,A),P))
        for lam in [(1,2,3),(5,1,2),(2,3,2)]:
            N=6
            Z=sum(x**N for x in lam);w=[F(x**N,Z) for x in lam]
            eps=sum(w[i]*Q[i][i] for i in range(3))
            for L in [F(1,3),F(1),F(2),F(20),F(120),F(1000)]:
                terms=[(j,i) for i,j in product(range(3),repeat=2) if w[i]<=L*w[j]]
                W=lambda A:sum(w[i]*A[j][i]**2 for j,i in terms)
                ck(W(qa)<=L*eps and W(paq)<=eps and W(err)<=2*(1+L)*eps);rat+=1
            for M in [qa,paq,err,A]:
                wm=lambda t:F(sum(lam[i]**(N-t)*lam[j]**t*M[j][i]**2 for i,j in product(range(3),repeat=2)),Z)
                for t in range(1,N):
                    ck(wm(t)**N<=wm(0)**(N-t)*wm(N)**t);hold+=1
counts["noncommuting ordered-ratio sums"]=rat
counts["exact weighted Holder sums"]=hold
# Original local complementary scalar derivative analytic finite check on full 2-mode holes.
n=0
def det2(a):return a[0][0]*a[1][1]-a[0][1]*a[1][0]
def inv2(a):return [[F(a[1][1],det2(a)),F(-a[0][1],det2(a))],[F(-a[1][0],det2(a)),F(a[0][0],det2(a))]]
for a,c,d in [(2,1,3),(4,-2,3),(1,F(1,3),2)]:
    S=[[a,c],[c,d]];B=mm(S,S);si=inv2(S)
    for f1,f2 in [(2,5),(-1,2),(0,-3),(-2,4)]:
        f=[[f1,0],[0,f2]];D=mm(mm(si,f),si)
        for t in [F(-1,19),F(1,23),F(1,7)]:
            bt=[[B[i][j]+t*f[i][j] for j in range(2)] for i in range(2)]
            ck(mm(mm(si,bt),si)==[[int(i==j)+t*D[i][j] for j in range(2)]for i in range(2)])
            ck(F(det2(bt),det2(B))==1+t*(D[0][0]+D[1][1])+t*t*det2(D));n+=1
counts["two-mode true complementary derivatives"]=n
print(counts)
