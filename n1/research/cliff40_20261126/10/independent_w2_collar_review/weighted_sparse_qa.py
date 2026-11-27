"""Exact sparse noncommuting AP Wilson curvature-form control on N=2."""
from itertools import product,combinations
from math import isqrt
import sympy as s
I=s.I; R=s.Rational; N=2
verts=list(product(range(N),repeat=4));ix={x:i for i,x in enumerate(verts)}
def step(x,mu,sgn):
    a=list(x);a[mu]=(a[mu]+sgn)%N;return tuple(a)
I3=s.eye(3);I4=s.eye(4);zero=s.zeros(2)
paulis=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1))
g=[s.diag(1,1,-1,-1)]+[zero.row_join(I*p).col_join((-I*p).row_join(zero)) for p in paulis]
def rot(t,axis):
    w=(1-t*t)/(1+t*t); v=s.eye(3)[:,axis]*(2*t/(1+t*t))
    x,y,z=v; X=s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
    A=(2*w*w-1)*I3+2*v*v.T+2*w*X
    assert A.T*A==I3 and A.det()==1
    assert 3-s.trace(A)<R(1,200)**2
    return A
root=(0,0,0,0);A=rot(R(1,1000),0); B=rot(R(1,1000),1)
assert A*B!=B*A
links={(root,1):A,(root,2):B}
def link(x,mu,a,seam=False):
    if a==1:r=links.get((x,mu),I3)
    else:r=links.get((step(x,mu,-1),mu),I3).T
    if seam and mu==0 and ((a==1 and x[0]==N-1) or (a==-1 and x[0]==0)):r=-r
    return r
def plaq(x,mu,nu,a,b):
    y=step(x,mu,a); w=step(x,nu,b);z=step(y,nu,b)
    return link(x,mu,a)*link(y,nu,b)*link(z,mu,-a)*link(w,nu,-b)
def ceil_sqrt(q,bits=24):
    frac=R(q)*2**(2*bits)
    hi=(int(frac.p)+int(frac.q)-1)//int(frac.q)
    r=isqrt(hi);r+=int(r*r<hi)
    return R(r,2**bits)
pairs=list(combinations(range(4),2))
square={(x,mu,nu):3-s.trace(plaq(x,mu,nu,1,1)) for x in verts for mu,nu in pairs}
bounds={k:ceil_sqrt(v) for k,v in square.items()}
V=dict.fromkeys(verts,R(0))
def scatter(z,value):V[z]+=value
for mu,nu in pairs:
  for x,a,b in product(verts,(-1,1),(-1,1)):
    y=step(x,mu,a);z=step(y,nu,b)
    k=step(x,mu,-1) if a<0 else x
    k=step(k,nu,-1) if b<0 else k
    expect=square[k,mu,nu]
    assert 3-s.trace(plaq(x,mu,nu,a,b))==expect
    d=bounds[k,mu,nu]
    scatter(x,3*d/8);scatter(z,3*d/8)
    if a==1:
        scatter(x,d/4);scatter(y,d/4);scatter(z,d/2)
Vtot=sum(V.values());assert Vtot==5*sum(bounds.values()) and 3*Vtot<R(9,10)
def norm(v):
    return sum((s.expand(s.conjugate(a)*a) for a in v),R(0))
def ip(a,b):
    return s.expand((a.conjugate().T*b)[0])
def Dirac(psi,m):
    dp={};wp={}
    pr=[{a:s.kronecker_product((I4-a*g[mu])/2,I3) for a in (-1,1)} for mu in range(4)]
    for x in verts:
        dv=(m+4)*psi[x];wv=4*psi[x]
        for mu,a in product(range(4),(-1,1)):
            v=s.kronecker_product(I4,link(x,mu,a,seam=True))*psi[step(x,mu,a)]
            dv-=pr[mu][a]*v;wv-=v/2
        dp[x]=dv;wp[x]=wv
    return dp,wp
src=[
 {x:s.eye(12)[:,0] if x==root else s.zeros(12,1) for x in verts},
 {x:s.Matrix([R(1+ix[x]+k,37)+I*R((ix[x]+k)%7,19) for k in range(12)]) for x in verts},
 {x:s.eye(12)[:,7] if x==(1,1,1,1) else s.zeros(12,1) for x in verts},
]
tests=0
for psi,m in product(src,(R(-1,2),R(-1,20),R(0))):
    d,w=Dirac(psi,m)
    nn=sum(norm(psi[x]) for x in verts);dn=sum(norm(d[x]) for x in verts)
    kw=sum(ip(psi[x],w[x]) for x in verts)
    v=sum(V[x]*norm(psi[x]) for x in verts)
    assert kw.is_Rational and dn>=m*m*nn+2*(1+m)*kw-v
    assert v<=3*Vtot*(kw+nn/N**2)
    tests+=1
print(f"{len(verts)} sites / {len(square)} positive plaquettes; {sum(1 for x in bounds.values() if x>0)} local nonzero defects")
print(f"exact oriented multiplicities and potential identity passed: sum(V)={Vtot}=5 sum(d)")
print(f"{tests} exact actual 4D AP spin-color quadratic form controls passed; independent analytic inequalities supply uniform N.")
