"""Independent rational countermodel / positive-form checks. No physical Wilson dynamics inferred."""
from itertools import product
from sympy import Matrix as M, Rational as Q, eye, zeros, diag, symbols, expand, diff, integrate
from collections import Counter

from pathlib import Path
from hashlib import sha1
root=Path(__file__).resolve().parent
frozen={"lift_score129.md":"ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671",
        "form_score129.md":"7f630b3ed6b99ca34f00316c66350e5af64b871c",
        "slice_form129.md":"9aac4b2aeffd623a8d4f6cee8255ec06244d7d37"}
for name,digest in frozen.items():
    content=(root/name).read_bytes()
    assert sha1(b"blob "+str(len(content)).encode()+bytes([0])+content).hexdigest()==digest
checks = Counter()
def check(name, test):
    assert test, name
    checks[name] += 1

# The A eigenbasis need not be the literal source basis: exact rational rotation.
O = M([[3,4,0],[-4,3,0],[0,0,5]])/5
A = O*diag(Q(1,7),Q(2,5),3)*O.T
K = M([[0,1,-2],[-1,0,1],[2,-1,0]])
D = A + K - eye(3)/21
G = D.inv()
delta = Q(1,7); P = (D+delta*eye(3)).inv()
check("twice resolvent", G==P+delta*P*P+delta**2*P*G*P)
check("nonnormal fixture", D.T*D!=D*D.T)
# B=A^.5 G A^.5 norm <=2 iff 4 A^-1 >= G.T A G.
def psd(H):
    if H!=H.T:return False
    from itertools import combinations
    return all(H.extract(I,I).det()>=0 for j in range(1,H.rows+1) for I in combinations(range(H.rows),j))
check("weighted inverse norm", psd(4*A.inv()-G.T*A*G))
z=symbols('z')
for h in product(range(-2,3),repeat=3):
    J=diag(*h); S2=(A.inv()*J*A.inv()*J).trace()
    check("lift trace sandwich", abs((G*J*G*J).trace()) <= 4*S2 <= 4*(A.inv()**2*J**2).trace())
    p=(D+z*J).det(); p0=p.subs(z,0)
    check("log det curvature", diff(p,z,2).subs(z,0)/p0-(diff(p,z).subs(z,0)/p0)**2==-(G*J*G*J).trace())

# Noncommuting dyadic fixture with a literal zero mode.
U=M([[1,0,0],[0,5,12],[0,-12,5]])*diag(1,Q(1,13),Q(1,13))
T=O*U
bands=[T[:,i]*T[:,i].T for i in range(3)]
ev=[Q(0),Q(-1,3),Q(3,4)]; eps=Q(1,4)
w=sum((bands[i]/(abs(ev[i])+eps) for i in range(3)),zeros(3))
# Rank-one compressions; Cauchy also valid for Q A Q having off-bin couplings.
bound=sum((A*bands[i]).trace()/(abs(ev[i])+eps) for i in range(3))
check("positive band order", A*w!=w*A and psd(bound*A.inv()-w))
for h in product(range(-2,3),repeat=3):
    J=diag(*h)
    check("ungapped product",0 <= (w*J*w*J).trace() <= bound**2*(A.inv()*J*A.inv()*J).trace())

# Real-space 4d two-site torus, mixed-sign links and noncommuting orthogonal
# color transports. Invert actual matrices instead of using a Fourier fixture.
vertices=list(product(range(2),repeat=4)); dim=len(vertices)
I=eye(2); R=M([[0,-1],[1,0]]); F=diag(1,-1); tol=Q(1,5)
A=(4+tol)*eye(2*dim); L=(4+tol)*eye(dim)
for idx,x in enumerate(vertices):
    for mu in range(4):
        y=tuple((s+int(j==mu))%2 for j,s in enumerate(x)); n=vertices.index(y)
        V=(I,R,F,R*F)[(idx+mu+sum(x)*(mu+1))%4]*(-1 if x[mu] else 1)
        A[2*idx:2*idx+2,2*n:2*n+2]-=V/2
        A[2*n:2*n+2,2*idx:2*idx+2]-=V.T/2
        L[idx,n]-=Q(1,2); L[n,idx]-=Q(1,2)
G=A.inv(); g=L.inv()
for i,j in product(range(dim),repeat=2):
    H=G[2*i:2*i+2,2*j:2*j+2]
    check("all-AP block majorization",psd(g[i,j]**2*I-H.T*H))
for T in [(0,), (1,), (0,1)]:
    R=max(sum(g[i,j]**2 for j,x in enumerate(vertices) if x[-1] in T) for i,y in enumerate(vertices) if y[-1] in T)
    for phase in range(5):
        h=[((i*5+phase*i*i+2)%7-3) if x[-1] in T else 0 for i,x in enumerate(vertices)]
        J=diag(*(value*F for value in h))
        check("slice real-space trace",0 <= (G*J*G*J).trace() <=2*R*sum(v*v for v in h))

# Signed Taylor increments, both directions on an asymmetric enlarged interval;
# constant integrated curvature bound does not use average-of-sup interchange.
m,u=symbols("m u"); p=m**4+2*m**3+5*m**2
for k in range(-5,6):
    t=Q(k,8); a,b=Q(-1,2),Q(1,2)
    rem=p.subs(m,m+t)-p-t*diff(p,m)
    check("ordered fixed profile Fubini", integrate(rem,(m,a,b))==t*t*integrate(integrate((1-u)*diff(p,m,2).subs(m,m+u*t),(m,a,b)),(u,0,1)))
# The geometric mean is what average logs bound: different symmetric laws
# q=+-1 and +-2, h=log2, each centered. Strict Jensen; adaptive choice differs.
r,s=Q(5,4),Q(17,8)
check("mass mixing distinction", r*s < ((r+s)/2)**2)
for c in [Q(1,11),Q(3,8),1]:
    for B in [Q(1,5),1,3]:
        for k in range(100):
            d=Q(k,19); h=min(d/(2*B),c)
            check("clipped dual", h*d-B*h*h >= min(d*d/(4*B),c*d/2))
print("PASS", dict(checks), "total", sum(checks.values()))
