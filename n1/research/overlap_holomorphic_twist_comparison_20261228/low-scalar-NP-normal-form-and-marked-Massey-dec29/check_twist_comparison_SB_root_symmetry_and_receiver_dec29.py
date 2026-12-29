"""Exact algebra for the conditional same-root covariance and stable receiver.
No lattice integration, no interacting coefficient or source matching."""
import itertools as it
import sympy as s
pairs=list(it.combinations(range(4),2))
vs=s.symbols('v:6', real=True)
# Signed permutation representation on oriented two-form coordinates.
def wedge_rep(p,sign):
    R=s.zeros(6)
    for k,(i,j) in enumerate(pairs):
        a,b=p[i],p[j]
        R[pairs.index(tuple(sorted((a,b)))),k]=sign[i]*sign[j]*(1 if a<b else -1)
    return R
# Reflection eliminates every off-diagonal covariance entry independently.
for i,j in it.combinations(range(6),2):
    k=next(iter(set(pairs[i]) ^ set(pairs[j])))
    sig=[-1 if l==k else 1 for l in range(4)]
    a=wedge_rep(tuple(range(4)),sig)
    assert a[i,i]*a[j,j]==-1
# All pairs in one permutation orbit.
orbit={next(i for i in range(6) if wedge_rep(p,(1,)*4)[i,0]!=0) for p in it.permutations(range(4))}
assert orbit==set(range(6))
# Hodge star for oriented Euclidean 4-frame.
H=s.zeros(6)
for i,p in enumerate(pairs):
    q=tuple(k for k in range(4) if k not in p)
    seq=p+q
    H[pairs.index(q),i]=(-1)**sum(seq[a]>seq[b] for a,b in it.combinations(range(4),2))
f=s.Matrix([0,1,s.I,s.I,-1,0])
assert H*f==f and (f.T*f)[0]==0
# A correlated spin weight invalidates replacing componentwise covariance
# by its average. Two positive gauge matrices with same mean scalar.
A=s.eye(6); A[1,1]=2; A[2,2]=0
B=2*s.eye(6)-A
# Positive semidefinite enough; add identity to make positive definite.
A+=s.eye(6); B+=s.eye(6)
assert (A+B)/2==2*s.eye(6)
assert (f.T*(A+B)*f)[0]==0
assert (f.T*(A+2*B)*f)[0]!=0
# Stable full-column-rank complement. Tree and first-lift scaled matrix
# may rotate; exact candidate residual loses no extra t inverse.
t=s.symbols('t', positive=True)
D=s.Matrix([[1,0,t],[0,1,2*t]])
E=s.Matrix([[1,0],[0,1],[0,0]])
Ac=D*E
Aplus=(Ac.T*Ac).inv()*Ac.T
F=s.Matrix([1,t,1])
b=2*t
G=-D*F/b
Y=F-E*Aplus*D*F
K=E*Aplus*G
assert D*Y==s.zeros(2,1)
assert D*K==G and Y==F+b*K
# Scaled receiver column error O(t^2): unscaled O(t^3).
Btrue=s.Matrix([[1,0],[0,1],[t,2*t]])
Bapprox=Btrue+s.Matrix([[t**3,0],[0,t**2],[0,t**2]])
c=s.Matrix([1,s.Rational(13,48)*b*t])
res=(Btrue-Bapprox)*c
assert all(s.limit(x/t**2,t,0)==0 for x in res)
print("PASS: 15 reflection zeros; six-pair orbit; null selfdual F++; anisotropic correlated example; exact closure and candidate tolerance.")
