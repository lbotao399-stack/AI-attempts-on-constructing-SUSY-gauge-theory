"""Independent exact fixtures supporting (not mechanizing) the all-cofacial analytic proof."""
from fractions import Fraction as F
from math import factorial,comb
from itertools import product
import random
rng=random.Random(122)
vs=list(product(range(3),repeat=4))
def add(v,i): return tuple((a+(i==k))%3 for k,a in enumerate(v))
ps=[((v,i),(add(v,i),j),(add(v,j),i),(v,j)) for v in vs for i in range(4) for j in range(i+1,4)]
inc=0
for s in range(12):
    E={(v,i):F(rng.randrange(1,17),1001) for v in vs if v[3]<2 for i in range(3) if s%4==0 or rng.randrange(3)}
    assert max(sum(sum(q in E for q in p) for p in ps if e in p) for e in E)<=19
    assert sum(sum(E.get(q,0) for q in p)**2 for p in ps)<=19*sum(x*x for x in E.values())
    inc+=len(E)
one=(1,0,0,0)
def mul(x,z):
    a,b,c,d=x; w,i,j,k=z
    return (a*w-b*i-c*j-d*k,a*i+b*w+c*k-d*j,a*j-b*k+c*w+d*i,a*k+b*j-c*i+d*w)
def cc(x): return (x[0],-x[1],-x[2],-x[3])
def sc(a,v): return tuple(a*x for x in v)
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
vlist=[(F(3,5),F(4,5),0,0),(0,F(5,13),F(12,13),0),(F(1,2),)*4,(F(4,5),0,0,F(3,5))]
axes=[(0,1,0,0),(0,0,F(3,5),F(4,5)),(0,F(2,3),F(1,3),F(2,3))]
def conv_pol(p,q,lim):
    r=[(0,0,0,0)]*(lim+1)
    for i,a in enumerate(p):
        for j,b in enumerate(q[:lim+1-i]):
            r[i+j]=plus(r[i+j],mul(a,b))
    return r
tc=0; lim=8
for s in range(38):
    total=F(0); R=[one]
    for m in range(4):
        U=rng.choice(vlist); L=rng.choice(axes); r=F(rng.randint(0,17),997)
        total+=r; rots=[one]
        for k in range(1,lim+1): rots.append(sc(r/k,mul(L,rots[-1])))
        direct=[mul(x,U) for x in rots]
        if m>=2: direct=[cc(x) for x in direct]
        R=conv_pol(R,direct,lim)
    for k in range(lim+1):
        assert abs(factorial(k)*R[k][0])<=total**k
        tc+=1
# Coherent conditional shared plaquette with q free links; Haar projects the
# full real PW finite character expansion of the actual half-trace monomial.
def b(m,k): return F(comb(m,(m-k)//2),2**m) if abs(k)<=m and (m-k)%2==0 else 0
pw=0
for m in range(2,19,2):
    for j in range(0,m//2+1):
        cj=b(m,2*j)-b(m,2*j+2)
        # Integrate against chi_j(P) by exact SU2 radial Weyl identity.
        orig=sum(b(m,w)-(b(m,w+2)+b(m,w-2))/2 for w in range(-2*j,2*j+1,2))
        assert cj==orig
        for q in (2,3,4):
            vals=[F(200+i,199) for i in range(q)]
            cf=F(1)
            for z in vals:
                C=(z+1/z)/2; S=(z-1/z)/2; n=2*j
                cf*=sum(F(comb(n,k),k+1)*C**(n-k)*S**k for k in range(0,n+1,2))
            mult=F(1)
            for z in vals: mult*=sum(z**(2*k) for k in range(-j,j+1))/(2*j+1)
            assert cf*cj==mult*orig
            pw+=1
assert F(1,2)+F(1,24*99)<F(10,19)
assert F(19,20)*8/10>F(3,4)
print(f'PASS: {inc} two-clock incidence checks, {tc} noncommuting true quaternion plaquette derivatives, {pw} cofacial Wilson character fixtures, two exact exponent guards')
