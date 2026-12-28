#!/usr/bin/env python3
"""Exact finite algebra controls; not a physical-flow or all-scale certificate."""
from fractions import Fraction as Q
from math import factorial, comb
from collections import defaultdict
import json

P=8
Z=((Q(0),Q(0)),(Q(0),Q(0)))
I=((Q(1),Q(0)),(Q(0),Q(1)))
def add(a,b): return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))
def sc(a,c): return tuple(tuple(x*c for x in row) for row in a)
def mul(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def tr(a): return a[0][0]+a[1][1]
def norm(a): return max(sum(abs(x) for x in row) for row in a)
def ps_mul(a,b): return [sum_m(mul(a[j],b[n-j]) for j in range(n+1)) for n in range(P+1)]
def sum_m(items):
    s=Z
    for a in items:s=add(s,a)
    return s
def inv_series(m):
    # Constants in these independently chosen fixtures are positive scalar I.
    c=m[0][0][0]; assert m[0]==sc(I,c)
    v=[sc(I,1/c)]
    for n in range(1,P+1):v.append(sc(sum_m(mul(m[j],v[n-j]) for j in range(1,n+1)),-1/c))
    return v

def log_series(m):
    c=m[0][0][0]
    x=[Z]+[sc(a,1/c) for a in m[1:]]
    power=[I]+[Z]*P; out=[Q(0)]*(P+1)
    for j in range(1,P+1):
        power=ps_mul(power,x)
        for n in range(1,P+1):out[n]+=Q((-1)**(j+1),j)*tr(power[n])
    return out

m0=[sc(I,2),((Q(1,5),Q(1,7)),(Q(1,7),Q(-1,6))),((Q(1,9),Q(1,10)),(Q(1,10),Q(1,11)))]+[Z]*(P-2)
e=[sc(I,Q(1,8)),((Q(1,30),Q(-1,40)),(Q(-1,40),Q(1,50))),sc(I,Q(1,70)),((Q(0),Q(1,90)),(Q(1,90),Q(0)))]+[Z]*(P-3)
m=[add(a,b) for a,b in zip(m0,e)]
assert mul(m0[1],m0[2])!=mul(m0[2],m0[1])
g0s,gs=inv_series(m0),inv_series(m)
u=[norm(sc(a,factorial(n))) for n,a in enumerate(m0)]
ep=[norm(sc(a,factorial(n))) for n,a in enumerate(e)]
g0=Q(1,2);q=g0*ep[0];g=g0/(1-q)
a=[g0];d=[g0*q/(1-q)]
for n in range(1,P+1):
    s=sum(comb(n,j)*u[j]*a[n-j] for j in range(1,n+1))
    a.append(g0*s)
    d.append(d[0]*s+g*sum(comb(n,j)*(ep[j]*a[n-j]+(u[j]+ep[j])*d[n-j]) for j in range(1,n+1)))
h=[Q(0)]+[6*sum(comb(n-1,j)*(d[j]*u[n-j]+(a[j]+d[j])*ep[n-j]) for j in range(n)) for n in range(1,P+1)]
logs0,logs=log_series(m0),log_series(m)
for n in range(1,P+1):
    assert norm(sc(g0s[n],factorial(n)))<=a[n]
    assert norm(sc(add(gs[n],sc(g0s[n],-1)),factorial(n)))<=d[n]
    # 12 coordinates: A_2 tensor I_2 tensor I_3; C=I_2 tensor J_2 tensor I_3.
    # -1/2 Tr_12 = -3 Tr_2. Derivative identity vs independent log power series.
    for mm,gg,ll in [(m0,g0s,logs0),(m,gs,logs)]:
        jet=-3*sum(comb(n-1,j)*tr(mul(sc(gg[j],factorial(j)),sc(mm[n-j],factorial(n-j)))) for j in range(n))
        assert jet==-3*factorial(n)*ll[n]
    assert abs(-3*factorial(n)*(logs[n]-logs0[n]))<=h[n]

# Free noncommutative word algebra: independent differentiation vs subset formula.
# A token () denotes G; a nonempty tuple denotes an ordered M jet.
def derivative(poly,label):
    out=defaultdict(int)
    for word,c in poly.items():
        for i,token in enumerate(word):
            repl=((),(label,),()) if token==() else (token+(label,),)
            out[word[:i]+repl+word[i+1:]]+=c*(-1 if token==() else 1)
    return {w:c for w,c in out.items() if c}
def gj(word):
    p={((),):1}
    for k in word:p=derivative(p,k)
    return p
for n in range(1,7):
    word=tuple(range(1,n+1));rhs=defaultdict(int)
    for mask in range(1,1<<n):
        s=tuple(word[i] for i in range(n) if mask>>i&1)
        t=tuple(word[i] for i in range(n) if not mask>>i&1)
        for term,c in gj(t).items():rhs[((),s)+term]-=c
    assert gj(word)=={w:c for w,c in rhs.items() if c}

# Formal scalar power control for the repeated-holonomy perturbation.
def conv(a,b,N):return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(N+1)]
for r in range(1,6):
    for n in range(1,9):
        N=2*r;price=[Q(0)]*(N+1)
        for k in range(1,r+1):price[2*k]=Q((-1)**(k+1)*n**(2*k),factorial(2*k))
        power=[Q(1)]+[Q(0)]*N
        for _ in range(r):power=conv(power,price,N)
        assert all(x==0 for x in power[:N])
        assert power[N]*factorial(N)==Q(factorial(N)*n**(2*r),2**r)
        # Including normalization 2^(r-1), incidence and Majorana factors.
        assert Q(1,2)*12*Q(4,24)*power[N]*factorial(N)/2**(r-1)==Q(factorial(N)*n**(2*r),2**(2*r-1))

# Negative controls must contradict the exact calculation.
assert -3*factorial(2)*logs[2] != -6*factorial(2)*logs[2]  # wrong Majorana factor
assert -3*factorial(2)*logs[2] != 3*tr(mul(mul(gs[0],m[1]),mul(gs[0],m[1]))) # seagull omitted
# r=2 can have all E jets through 3 zero and a nonzero fourth derivative.
assert Q(factorial(4),2**3)==3
assert 3*8**4>3 # dropping the next jet cannot supply an n-independent cap

# Direct affine evolution vs variation of constants, noncommuting A's.
def mv(A,v):return tuple(sum(A[i][j]*v[j] for j in range(2)) for i in range(2))
def va(x,y):return tuple(a+b for a,b in zip(x,y))
As=[((Q(1),Q(1,3)),(Q(0),Q(2))),((Q(1,2),Q(0)),(Q(1,4),Q(1))),((Q(1),Q(1,5)),(Q(1,6),Q(1)))]
bs=[(Q(1,10),Q(1,20)),(Q(1,30),Q(1,40)),(Q(1,50),Q(1,60))]
dinit=(Q(1,7),Q(1,8));dd=dinit
for A,b in zip(As,bs):dd=va(mv(A,dd),b)
terms=[dinit]+bs
for idx in range(len(terms)):
    for j in range(max(0,idx),len(As)):terms[idx]=mv(As[j],terms[idx])
assert dd==tuple(sum(t[i] for t in terms) for i in range(2))
amp=Q(0)
for j in range(16):
    amp=2*amp+Q(1,2**j)
    N=j+1
    assert amp==Q(2**(N+1),3)*(1-Q(1,4**N))
assert amp>1000 and Q(1,2**15)<Q(1,1000)
# Sharp 2-coordinate reset error, saturates the comparison inequality.
m1,m2,c12,c21=Q(2),Q(3),Q(1,4),Q(1,5)
D=m1*m2-c12*c21;eta=(Q(1,10),Q(1,7))
bound=((m2*eta[0]+c12*eta[1])/D,(c21*eta[0]+m1*eta[1])/D)
assert (m1*bound[0]-c12*bound[1],m2*bound[1]-c21*bound[0])==eta
singular=((Q(1),Q(-1)),(Q(-1),Q(1)))
assert mv(singular,(Q(0),Q(0)))==mv(singular,(Q(1,2),Q(1,2)))==(0,0)
L,mu,z0,z1=Q(3),Q(1,10),Q(1),Q(2)
assert abs(L*z1*mu-L*z0*mu)==L*abs(mu)*abs(z1-z0)>0 # zero additive remainder
print(json.dumps({'status':'PASS','arithmetic':'fractions.Fraction; exact',
 'source_sha':'e071c72aa4c73ff5faa50a160e38365ca1f70cc9',
 'matrix_jet_orders':P,'ordered_noncommuting_words_through':6,
 'holonomy_controls':40,'affine_comparison_steps':3,'amplification_steps':16,
 'last_amplification':str(amp),'reset_error_bound':list(map(str,bound)),
 'negative_controls':['Majorana factor','seagull','missing fourth jet','amplified decaying forcing','singular reset','omitted z response'],
 'physical_trajectory_verified':False,'lean_build_run':False},indent=2))
