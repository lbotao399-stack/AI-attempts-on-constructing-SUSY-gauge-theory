"""Exact Grassmann operator, source extraction and graded price checks.
Source donor/physical lattice transfer lives in the accompanying mathematical proof.
"""
from fractions import Fraction as F
from itertools import product

def sign(a,b):
    return (-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
def clean(a):return {k:v for k,v in a.items() if v}
def add(a,b):
    o=dict(a)
    for k,v in b.items():o[k]=o.get(k,F(0))+v
    return clean(o)
def scale(a,s):return clean({k:s*v for k,v in a.items()})
def mul(a,b):
    o={}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j:o[i|j]=o.get(i|j,F(0))+sign(i,j)*x*y
    return clean(o)
def der(a,i):
    return {m^(1<<i):v*(-1)**(m&((1<<i)-1)).bit_count() for m,v in a.items() if m>>i&1}
def left(a,i):return mul({1<<i:F(1)},a)
def op(S,M):
    def run(a):
        o={}
        for i,j,c in S:o=add(o,scale(der(der(a,i),j),c))
        for i,j,c in M:o=add(o,scale(left(der(a,i),j),c))
        return o
    return run
def expop(D,a,n):
    out=dict(a);cur=dict(a)
    for k in range(1,n+1):
        cur=scale(D(cur),F(1,k));out=add(out,cur)
    assert not D(cur)
    return out
def excess(D,a,n):return add(expop(D,a,n),scale(a,-1))
def subst(a,repl,total):
    o={}
    for m,c in a.items():
        z={0:c}
        for i in range(total):
            if m>>i&1:z=mul(z,repl.get(i,{1<<i:F(1)}))
        o=add(o,z)
    return o
def pf(S,I):
    if not I:return F(1)
    if len(I)%2:return F(0)
    return sum((-1)**(j+1)*S.get((I[0],I[j]),F(0))*pf(S,I[1:j]+I[j+1:]) for j in range(1,len(I)))
def wick(S,a,n):
    o={}
    for m,c in a.items():
        I=[i for i in range(n) if m>>i&1]
        k=m&~((1<<n)-1)
        o[k]=o.get(k,F(0))+c*pf(S,I)
    return clean(o)
def meanmap(rows):
    o={}
    for i,j,c in rows:o[i]=add(o.get(i,{}),{1<<j:c})
    return o

n=4;t=8
n_comm=n_cast=n_grade=n_group=0
for a,b in product([F(-1,3),F(1,4),F(2)],repeat=2):
    cov1=[(0,1,a),(2,3,b)]
    cov2=[(0,2,b),(1,3,-a)]
    mean1=[(0,4,b),(2,5,a),(3,7,b)]
    mean2=[(0,6,-a),(1,5,b),(3,4,a)]
    short=[(i,i+4,F(1,3)) for i in range(n)]
    D=op(cov1,mean1);E=op(cov2,mean2);DE=op(cov1+cov2,mean1+mean2)
    S={(i,j):c for i,j,c in cov1+cov2}
    m0=meanmap(short);m=meanmap(short+mean1+mean2)
    m0={i:m0.get(i,{}) for i in range(n)}
    shifted={i:add({1<<i:F(1)},m.get(i,{})) for i in range(n)}
    for mask in range(1<<t):
        x={mask:F(1)}
        assert D(E(x))==E(D(x))
        n_comm+=1
        one=expop(D,expop(E,x,n),n);both=expop(DE,x,n)
        assert one==both
        lhs=subst(one,m0,t);rhs=wick(S,subst(x,shifted,t),n)
        assert lhs==rhs
        n_cast+=1
        selected=excess(D,excess(E,x,n),n)
        p=(mask&((1<<n)-1)).bit_count()
        if selected:assert p>=2
        for k in selected:assert (k&((1<<n)-1)).bit_count()<=p-2
        n_grade+=1
        assert expop(D,expop(D,x,n),n)==expop(op(cov1+cov1,mean1+mean1),x,n)
        n_group+=1
# Genuine disjoint local treatments commute through disjoint even factors.
n_fact=0
for a,b,c in product([F(-1,2),F(1,3),F(2)],repeat=3):
    D=op([(0,1,a)],[(0,4,b),(1,5,c)])
    E=op([(2,3,c)],[(2,6,a),(3,7,b)])
    P={0:F(1),3:a,17:b,48:c} # fields 0,1 and retained 4,5
    Q={0:F(1),12:b,68:c,192:a} # fields 2,3 and retained 6,7
    assert expop(D,expop(E,mul(P,Q),4),4)==mul(expop(D,P,4),expop(E,Q,4))
    assert excess(D,{0:F(1)},4)=={}
    n_fact+=1
# Shared original source tag saturation: no independent copy allowed.
D=op([],[(0,4,F(1))]);E=op([],[(1,4,F(1))])
assert excess(D,excess(E,{3:F(1)},4),4)=={}
assert excess(D,{1:F(1)},4)=={16:F(1)}
# Radius extraction exact finite grade bound, physical source weights unchanged.
n_tariff=0
for tau,hin,h0,nT,p in product([F(1,5),F(1,2),F(1)], [F(1),F(3),F(7)],
                               [F(1,10),F(1,2),F(2)],range(8),range(8)):
    if h0<=tau*hin and nT<=p:
        assert (h0/hin)**p/tau**nT<=1
        n_tariff+=1
# Actual mean substitution row is a contraction in weighted coefficient l1.
def norm(poly,h,rr):
    return sum(abs(c)*h**(m&15).bit_count()*F(rr)**((m>>4).bit_count()) for m,c in poly.items())
n_sub=0
for h,rr in product([F(1),F(2),F(5)],[F(1,3),F(1),F(2)]):
    maps={i:{1<<(i+4):F(1,4),1<<(((i+1)%4)+4):F(-1,4)} for i in range(4)}
    if rr/2<=h:
        for mask in range(256):
            p={mask:F(1)}
            assert norm(subst(p,maps,8),h,rr)<=norm(p,h,rr)
            n_sub+=1
print("PASS commuting",n_comm,"full Cast Wick",n_cast,"degree",n_grade,
      "grouping",n_group,"disjoint",n_fact,"shared tag negative 1","radius tariff",n_tariff,"short contraction",n_sub)
