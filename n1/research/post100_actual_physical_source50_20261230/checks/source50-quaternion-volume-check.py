"""Exact rational quaternion volume sampling and horizontal Fisher identities."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
R=Random(17329)
def q(*a): return tuple(F(v) for v in a)
zero=q(0,0,0,0); one=q(1,0,0,0)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-v for v in a)
def smul(a,s): return tuple(s*v for v in a)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
    w,x,y,z=a; t,u,v,s=b
    return (w*t-x*u-y*v-z*s,w*u+x*t+y*s-z*v,w*v-x*s+y*t+z*u,w*s+x*v-y*u+z*t)
def n2(a): return sum(v*v for v in a)
def inv(a): return smul(conj(a),1/n2(a))
def dot(a,b):
    r=zero
    for x,y in zip(a,b): r=add(r,mul(x,conj(y)))
    return r
def gram(a,b): return n2(a[0])+n2(a[1]), n2(b[0])+n2(b[1]),dot(a,b)
def det(a,b):
    h,k,z=gram(a,b); return h*k-n2(z)
def rownorm(a): return sum(n2(v) for v in a)
def solve(a,b,c,d,e,f):
    # Solve a*x+b*y=e, c*x+d*y=f over H with left coefficients.
    if a==zero: a,b,c,d,e,f=c,d,a,b,f,e
    assert a!=zero
    p=mul(c,inv(a)); d=add(d,neg(mul(p,b))); f=add(f,neg(mul(p,e)))
    y=mul(inv(d),f); x=mul(inv(a),add(e,neg(mul(b,y))))
    return x,y
def realdot(a,b): return sum(x*y for x,y in zip(a,b))
def frame(n,k):
    U=[[one if i==j else zero for j in range(n)] for i in range(n)]
    units=[one,q(0,1,0,0),q(0,0,1,0),q(0,0,0,1),q(F(1,2),F(1,2),F(1,2),F(1,2))]
    for _ in range(k):
        i,j=R.sample(range(n),2); h=R.choice(units)
        a,b=U[i][:],U[j][:]
        U[i]=[add(smul(x,F(3,5)),smul(mul(h,y),F(4,5))) for x,y in zip(a,b)]
        U[j]=[add(smul(y,F(3,5)),neg(smul(mul(conj(h),x),F(4,5)))) for x,y in zip(a,b)]
    return U
pairs=deficient=positive=0; strict_deficit=0; local_tests=0; fisher_tests=0; trace_tests=0
for n in range(3,8):
  for k in [0,1,2,5,12,25,40]:
    Q=frame(n,k)
    U=[r[:2] for r in Q]
    u=[smul(r[2],F(7,3)) for r in Q]; un=sum(n2(v) for v in u)
    assert un==F(49,9)
    # Verify actual orthogonality with quaternion noncommutativity.
    for a in range(2):
      for b in range(2):
        v=zero
        for r in U: v=add(v,mul(conj(r[a]),r[b]))
        assert v==(one if a==b else zero)
      v=zero
      for r,w in zip(U,u): v=add(v,mul(conj(r[a]),w))
      assert v==zero
    vel=[[smul(r[2],F(2,3)),mul(r[2],q(0,0,F(3,4),0))] for r in Q]
    hn=sum(rownorm(r) for r in vel); assert sum(rownorm(r) for r in U)==2
    Ds={}; W={}; E={}; capsum=0; fisher=F(0); dxsum=0
    for i,j in combinations(range(n),2):
        a,b=U[i],U[j]; A,B,z=gram(a,b); d=det(a,b); Ds[i,j]=d; assert d>=0
        va,vb=vel[i],vel[j]; Ad=2*sum(realdot(x,y) for x,y in zip(a,va)); Bd=2*sum(realdot(x,y) for x,y in zip(b,vb))
        zd=add(dot(va,b),dot(a,vb)); dD=Ad*B+A*Bd-2*realdot(z,zd); dxsum+=dD
        # replacement volume with u in first or second column
        d0=det([u[i],a[1]],[u[j],b[1]])
        d1=det([a[0],u[i]],[b[0],u[j]])
        assert d0>=0 and d1>=0; E[i,j]=(d0,d1); pairs+=1
        if d:
            positive+=1; x,y=solve(a[0],a[1],b[0],b[1],u[i],u[j])
            assert mul(a[0],x)==add(u[i],neg(mul(a[1],y)))
            assert mul(b[0],x)==add(u[j],neg(mul(b[1],y)))
            assert d*n2(x)==d0 and d*n2(y)==d1
            W[i,j]=d*(un+n2(x)+n2(y)); fisher+=dD*dD/d
        else:
            deficient+=1; assert dD==0
            if d0+d1: strict_deficit+=1
    assert sum(Ds.values())==1 and dxsum==0
    assert sum(a for a,b in E.values())==un and sum(b for a,b in E.values())==un
    assert un<=sum(W.values())<=3*un
    assert fisher<=16*hn; fisher_tests+=1
    for i in range(n):
        gi=rownorm(U[i])
        assert sum(d for I,d in Ds.items() if i in I)==gi
        assert sum(E[I][0] for I in E if i in I)==un*n2(U[i][1])+n2(u[i])
        assert sum(E[I][1] for I in E if i in I)==un*n2(U[i][0])+n2(u[i])
        w=sum(w for I,w in W.items() if i in I)
        assert gi*un<=w<=2*gi*un+2*n2(u[i]); local_tests+=1
print(f"PASS exact rational: 35 frames, {pairs} pairs ({positive} full-rank, {deficient} deficient), {strict_deficit} deficient replacements with nonzero volume; {local_tests} local leverage receivers; {fisher_tests} horizontal Fisher bounds")
