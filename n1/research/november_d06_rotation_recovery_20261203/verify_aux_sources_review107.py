"""Exact normalized two-step Berezin pullback on a charged coisometry with a singular fine precision."""
import sympy as sp
from sympy import QQ
K=QQ.algebraic_field(sp.sqrt(3))
o=K.one; z=K.zero; r=K.unit/3
assert r*r==o/3
u=[{1<<i:o} for i in range(8)]
def s(a,b):return {i:a*t for i,t in b.items() if a*t}
def add(*ps):
    v={}
    for p in ps:
        for i,t in p.items():v[i]=v.get(i,z)+t
    return {i:t for i,t in v.items() if t}
def wedge(a,b):
    v={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            n=sum((i>>(k+1)).bit_count() for k in range(8) if (j>>k)&1)
            v[i|j]=v.get(i|j,z)+(-1 if n%2 else 1)*x*y
    return {i:t for i,t in v.items() if t}
def pair(a,b,k):return add({0:o},s(k,wedge(a,b)))
def q(a,b):return add(s(K(3)/5,a),s(K(4)/5,b))
ql=[q(u[0],u[2]),q(u[1],u[3])]
# First calculation integrates original chi1, chi2 with full shifted precision.
e1=[add(u[4+i],s(-r,ql[i])) for i in range(2)]
e2=[add(u[6],s(-r,u[5])),add(u[7],s(r,u[4]))]
shifted=s(o/9,wedge(pair(*e1,K(3)),pair(*e2,K(3))))
# Second uses independent graded noises and the triangular source pullback.
x=[add(s(r,ql[i]),u[4+i]) for i in range(2)]
y=[add(s(r,x[1]),u[6]),add(s(-r,x[0]),u[7])]
rows=u[:4]+x+y
plain=s(o/9,wedge(pair(u[4],u[5],K(3)),pair(u[6],u[7],K(3))))
mapped=[{0:o}]
for row in rows:mapped += [wedge(m,row) for m in mapped]
assert len(mapped)==256
n=sing=nz=0
for d in [K(3),z,K(-1)]:
    fine=wedge(pair(u[0],u[1],K(2)),pair(u[2],u[3],d))
    raw=wedge(fine,shifted);tri=wedge(fine,plain)
    for i,test in enumerate(mapped):
        a=wedge(raw,{i:o}).get(255,z);b=wedge(tri,test).get(255,z)
        assert a==b
        n+=1
        if a:nz+=1
        if not d and a:sing+=1
    assert raw.get(255,z)==2*d==tri.get(255,z)
assert sing>0
print(f"PASS: {n} exact stacked-source coefficients including odd/zero values, {nz} nonzero, {sing} nonzero on singular fine vacuum. Native r²=1/3, full normalized contact covariance, nontrivial two-stage charged coisometries; coordinates, orders and denominators retained.")
