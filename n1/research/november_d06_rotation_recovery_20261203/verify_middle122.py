"""R122 exact independent-of-floating-point algebra checks, not a simulation of the Wilson ensemble."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
from pathlib import Path
import hashlib

def plus(a,b):
    c=dict(a)
    for m,v in b.items(): c[m]=c.get(m,0)+v
    return {m:v for m,v in c.items() if v}
def sc(x,a): return {m:x*v for m,v in a.items() if x*v}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            sign=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)&1
            k=i|j; c[k]=c.get(k,0)+(-1)**sign*x*y
    return {m:v for m,v in c.items() if v}
one={0:Q(1)}
def pexp(a):
    s=one; t=one
    for i in range(1,8):
        t=sc(Q(1,i),mul(t,a)); s=plus(s,t)
    assert not mul(t,a)
    return s
def inv(a):
    x=plus(one,sc(-1,a)); s=one; t=one
    for i in range(1,8):
        t=mul(t,x); s=plus(s,t)
    assert not t
    assert mul(s,a)==one==mul(a,s)
    return s
def avg(w,vec):
    s={}
    for x,v in zip(w,vec): s=plus(s,sc(x/sum(w),v))
    return s
def ext_case(seed):
    gs=[(Q(1),Q(0),Q(0),Q(0)),(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(5,13),0,Q(12,13),0),(Q(1,2),)*4]
    w=[Q(1+((i+1)*seed)%17) for i in range(4)]
    H=[]; O=[]
    for a,b,c,d in gs:
        # Exact adjoint quaternion rotation entries of noncommuting link values.
        mat=[[1-2*(c*c+d*d),2*(b*c-a*d),2*(b*d+a*c)],
             [2*(b*c+a*d),1-2*(b*b+d*d),2*(c*d-a*b)],
             [2*(b*d-a*c),2*(c*d+a*b),1-2*(b*b+c*c)]]
        hh={}; oo={}
        for i,j in product(range(3),range(3)):
            hh=plus(hh,{(1<<i)|(1<<(3+j)):Q(mat[(i+seed)%3][j])/(1+(seed%7))})
        for i in range(3):
            oo=plus(oo,{(1<<i)|(1<<(6+(i+seed)%3)):mat[i][(seed+1)%3]})
        H.append(pexp(hh)); O.append(oo)
    body=avg(w,H); n=avg(w,[mul(a,b) for a,b in zip(H,O)]); r=mul(inv(body),n)
    assert mul(body,r)==n
    for m in (0,3,6,12,48,192,257):
        f={m:Q(1)}
        assert avg(w,[mul(mul(h,plus(o,sc(-1,r))),f) for h,o in zip(H,O)])=={}
    return 7
ex=sum(ext_case(i) for i in range(1,22))

# Exact Haar SU(2) PW central Fourier coefficient (Weyl's sin² measure):
# pair the character with (z+1/z)^m for polynomials approximating exp(h cos).
def cf(m,k): return comb(m,(m-k)//2) if abs(k)<=m and (m-k)%2==0 else 0
ha=0
for m in range(30):
    for j in range(17):
        direct=sum(cf(m,k)-(cf(m,k-2)+cf(m,k+2))/Q(2) for k in range(-2*j,2*j+1,2))
        assert direct==cf(m,2*j)-cf(m,2*j+2)
        ha+=1

# Angularly averaged positive complex translation in Sym^(2j); take z=exp(t)>1
# rational, highest-weight matrix element (cosh t+x sinh t)^(2j), x uniform [-1,1].
ct=0
for z in [Q(41,40),Q(51,50),Q(7,6),Q(11,10)]:
    C=(z+1/z)/2; S=(z-1/z)/2
    for n in range(1,45):
        val=sum(Q(comb(n,k),k+1)*C**(n-k)*S**k for k in range(0,n+1,2))
        assert val==sum(z**(2*k-n) for k in range(n+1))/(n+1)
        assert val>=z**n/(n+1)
        ct+=1
# Rank and six-face budget: test arbitrary cofacial spacetime spatial edges on a
# true periodic 4-cube; every stored spatial link has exactly six incident faces.
inc=0
vs=list(product(range(3),repeat=4))
def add(v,i): return tuple((a+(i==k))%3 for k,a in enumerate(v))
faces=[((v,i),(add(v,i),j),(add(v,j),i),(v,j)) for v in vs for i in range(4) for j in range(i+1,4)]
for seed in range(24):
    E={(v,i):Q(1+((sum(v)+5*i+seed)%4),127) for v in vs for i in range(3)
       if ((sum((k+2)*a for k,a in enumerate(v))+7*i+seed)%17)<3}
    assert all(sum(z in p for p in faces)==6 for z in E)
    s=max(sum(k in E for k in p) for p in faces)
    assert sum(sum(E.get(k,0) for k in p)**2 for p in faces)<=6*s*sum(v*v for v in E.values())
    inc+=len(E)

# Rigorous interval for log(1/s_inf)=log((4+sqrt(11))) since s_inf reciprocal is
# (4+sqrt(11)), as (4+sqrt(11))(4-sqrt(11))=5.
def log_bounds(x):
    w=(x-1)/(x+1); terms=80
    assert 0<w<Q(4,5)
    lo=2*sum(w**(2*k+1)/(2*k+1) for k in range(terms))
    hi=lo+2*w**(2*terms+1)/(2*terms+1)/(1-w*w)
    return lo,hi
a,b=Q(33166247,10**7),Q(33166249,10**7)
assert a*a<11<b*b
lo,hi=log_bounds(4+a)[0],log_bounds(4+b)[1]
assert Q(19901,10000)<lo<hi<Q(19902,10000)
r=Q(471,20000)
assert 8*r*hi<Q(3,8)<8*r*lo+r*r/4
assert (Q(27,100)*8+Q(39,10)*2)*r<Q(3,5)
print(f'{ex} finite exterior resampling/annihilation identities, {ha} Haar Fourier coefficients, '
      f'{ct} imaginary character moments, {inc} actual spacetime six-face incidences; '
      'rigorous hopping+spin threshold brackets: PASS')
