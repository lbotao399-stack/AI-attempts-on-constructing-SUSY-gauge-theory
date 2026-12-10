#!/usr/bin/env python3
"""Exact rational complex arcs and real/complex finite original-style spectra."""
from fractions import Fraction as Q
from itertools import product

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,x): return (a[0]*x,a[1]*x)
def conj(a): return(a[0],-a[1])
def total(xs):
    s=(Q(0),Q(0))
    for x in xs: s=add(s,x)
    return s
def cpow(a,n):
    v=(Q(1),Q(0))
    for _ in range(n): v=mul(v,a)
    return v
def norm2(a): return a[0]**2+a[1]**2

roots=[(Q(0),Q(1)),(Q(-1),Q(0)),(Q(0),Q(-1))]
arcs=bound=nyquist=0
for N,rho,w in product(range(4,29,4),[Q(0),Q(1,8),Q(1,3),Q(1,2),Q(2,3),Q(3,4),Q(7,8),Q(99,100),Q(1)],roots):
    q=rho*rho
    d=(1-q)**2+q*(2-2*w[0])
    lhs=total(scale(cpow(conj(w),t),rho**(2*t+1)+rho**(2*N-2*t-1))
              for t in range(N))
    rhs=scale(add((Q(1),Q(0)),w),rho*(1-q)*(1-q**N)/d)
    assert lhs==rhs
    D=(1-q)*(1-q**(N-1))
    assert norm2(lhs)<=(16*D)**2 # d>=1/4; simple uniform constant
    arcs+=1;bound+=1
    if w==(-1,0):
        assert lhs==(0,0);nyquist+=1

# Hermitian matrix coefficients. Each equal-time index ordering is kept.
def make_matrix(n,seed,imag):
    M=[[(Q(0),Q(0)) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            v=(Q((i+2)*(j+3)+seed,17+i+j), Q(seed+i-j,19+i+j) if imag and i!=j else Q(0))
            M[i][j]=v; M[j][i]=conj(v)
    return M

def clock(m,N,F,G,t):
    # lambda_i=m_i^2, exactly evaluate the thermal half powers.
    return total(scale(mul(F[i][j],G[j][i]),
                       m[i]**(2*N-2*t-1)*m[j]**(2*t+1))
                 for i in range(len(m)) for j in range(len(m)))

def dsum(m,N,H):
    return sum((m[i]**(2*N)-m[i]**(2*N-2)*m[j]**2)*norm2(H[i][j])
               for i in range(len(m)) for j in range(len(m)))

def arc_factor(N,rho,w):
    q=rho*rho
    return scale(add((Q(1),Q(0)),w),rho*(1-q)*(1-q**N)/((1-q)**2+q*(2-2*w[0])))

spectra=pair_checks=complex_controls=0
for N,m,seed,imag in product([4,8,12],[[Q(3),Q(2),Q(1)],[Q(4),Q(4),Q(1),Q(0)],[Q(5,4),Q(1),Q(1,2)]],range(1,5),[False,True]):
    F=make_matrix(len(m),seed,imag)
    G=make_matrix(len(m),seed+3,imag)
    c=[clock(m,N,F,G,t) for t in range(N)]
    assert c==[conj(v) for v in c[::-1]]
    if not imag:
        assert c==c[::-1]
    sym=[scale(add(c[t],c[N-1-t]),Q(1,2)) for t in range(N)]
    if imag and sym!=c: complex_controls+=1
    for w in roots:
        lhs=total(mul(cpow(conj(w),t),s) for t,s in enumerate(sym))
        rhs=total(scale(arc_factor(N,m[j]/m[i],w),
                            m[i]**(2*N)*mul(F[i][j],G[j][i])[0])
                  for i in range(len(m)) for j in range(len(m)) if m[i]>m[j])
        assert lhs==rhs
        assert dsum(m,N,F)>=0 and dsum(m,N,G)>=0
        assert norm2(lhs)<=16**2*dsum(m,N,F)*dsum(m,N,G)
        if w==(-1,0): assert lhs==(0,0)
        pair_checks+=1
    spectra+=1
assert complex_controls>0
print(f"PASS: {arcs} half arcs, {bound} hard bounds, {nyquist} Nyquist zeros; {spectra} exact spectra, {pair_checks} mixed f-sum checks, {complex_controls} nonsymmetric complex controls")
# Exact two-coordinate derivatives of scalar magnetic f times Fock matrix C.
def padd(a,b):
    out=dict(a)
    for key,v in b.items(): out[key]=out.get(key,0)+v
    return {k:v for k,v in out.items() if v}
def pmul(a,b):
    out={}
    for (i,j),x in a.items():
        for (s,t),y in b.items():
            k=(i+s,j+t); out[k]=out.get(k,0)+x*y
    return {k:v for k,v in out.items() if v}
def pd(a,k):
    return {tuple(m-(j==k) for j,m in enumerate(key)):v*key[k]
            for key,v in a.items() if key[k]}
contacts=nonzero=0
for seed,i,j,a,b in product(range(1,6),range(2),range(2),range(3),range(3)):
    f={(0,0):seed,(1,0):Q(2,seed),(0,1):-seed,(2,1):1,(1,2):Q(1,3)}
    C={(0,0):a+b+1,(1,1):seed+a,(3,0):b+1,(0,2):Q(a+2,b+3)}
    lhs=padd(pd(pd(pmul(f,C),j),i), {k:-v for k,v in pmul(f,pd(pd(C,j),i)).items()})
    rhs=padd(pmul(pd(pd(f,j),i),C),
             padd(pmul(pd(f,i),pd(C,j)),pmul(pd(f,j),pd(C,i))))
    assert lhs==rhs
    contacts+=1;nonzero+=bool(rhs)
assert nonzero>0
print(f"PASS: {contacts} exact polynomial Hessian-contact entries, {nonzero} nonzero controls")
