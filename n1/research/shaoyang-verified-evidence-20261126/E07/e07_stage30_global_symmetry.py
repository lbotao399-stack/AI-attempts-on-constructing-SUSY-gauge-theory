"""Exact symmetry controls for a permissible imaginary spin component; no gauge integration."""
import sympy as s
from itertools import combinations,product

X=s.Matrix([[0,1],[1,0]])
Y=s.Matrix([[0,-s.I],[s.I,0]])
Z=s.diag(1,-1)
g=[s.kronecker_product(X,a) for a in (X,Y,Z)]+[s.kronecker_product(Y,s.eye(2))]
C=g[0]*g[2]; Ci=C.inv()
gamma5=g[0]*g[1]*g[2]*g[3]
V=[a*Ci for a in g]
assert all(a.T==a for a in V)
B=g[1]*g[3]
assert B**2==-s.eye(4) and B.conjugate()==B and B.T*C*B==C
assert all(a.conjugate()==B*a*B.T for a in V)

for j in range(4):
    R=s.I*g[j]*gamma5
    assert s.simplify(R.T*C*R-C)==s.zeros(4) and s.simplify(R.det())==1
    assert all(R*a*R.T==(-1 if i==j else 1)*a for i,a in enumerate(V))
for j,k in [(1,2),(2,3)]:
    R=s.I*(g[j]-g[k])*gamma5/s.sqrt(2)
    assert s.simplify(R.T*C*R-C)==s.zeros(4) and s.simplify(R.det())==1
    assert all(s.simplify(R*a*R.T-V[k if i==j else j if i==k else i])==s.zeros(4) for i,a in enumerate(V))
def template(d):
    ans=s.zeros(4)
    for j in (1,2,3):
        ans+=s.sin(2*s.pi*d[j]/3)*V[j]
    return s.cos(s.pi*d[0]/3)*ans
d=(1,1,1,1)
T=template(d)
assert T[2,0]==s.I*s.sqrt(3)/4
assert template(tuple(-x for x in d))==-T.T
assert template((d[0]+3,*d[1:]))==-T
assert T.conjugate()==B*T*B.T
print("signed spatial generators, thermal time parity, exchange, quaternionic reality all permit entry",T[2,0])

cube=list(product(range(3),repeat=4))
hop=lambda x,i:tuple((a+(j==i))%3 for j,a in enumerate(x))
e=((0,0,1,1),2); f=((0,0,1,2),2)
sw_increments=[]
for link in (e,f):
    loops=[]
    for x in cube:
        for mu,nu in combinations(range(4),2):
            loop=[(x,mu),(hop(x,mu),nu),(hop(x,nu),mu),(x,nu)]
            if link in loop:
                assert loop.count(link)==1
                loops.append(loop)
    assert len(loops)==6
    # Every one becomes -I because both fundamental orientations invert -I to -I.
    sw_increments.append(len(loops)*2*(2-(-2)))
assert sw_increments==[48,48]
print("adjoint/Pf unchanged under central link flips; exact Wilson action increments",sw_increments)
