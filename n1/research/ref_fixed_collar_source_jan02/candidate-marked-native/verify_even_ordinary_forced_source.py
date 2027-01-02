"""Exact finite checks for same-tag Ride opening and gauge proof receiver.
Independent algebra diagnostic; not a native compiler replay.
"""
import sympy as S
from itertools import product
I=S.I
def exterior_mul(p,q):
    out={}
    for a,c in p.items():
      for b,d in q.items():
        if a&b:continue
        sign=(-1)**sum(1 for i in range(8) for j in range(8) if i>j and a>>i&1 and b>>j&1)
        out[a|b]=out.get(a|b,0)+sign*c*d
    return {k:S.expand(v) for k,v in out.items() if S.expand(v)!=0}
def add(p,q):
    r=p.copy()
    for k,v in q.items():r[k]=r.get(k,0)+v
    return {k:S.expand(v) for k,v in r.items() if S.expand(v)!=0}
def scale(p,d):return {k:S.expand(v*d) for k,v in p.items() if S.expand(v*d)!=0}
def line(K):
    n=K.rows; return {1<<i|1<<j:S.expand((K[i,j]-K[j,i])/2) for i in range(n) for j in range(i+1,n) if S.expand(K[i,j]-K[j,i])!=0}
K=S.Matrix([[0,2+I,-1],[-2-I,0,3-I],[1,-3+I,0]])
Ws=[S.Matrix([[1+I,2,0],[2,0,1],[0,1-I,3]]),S.Matrix([[0,1,I],[1,0,2-I],[2,1,0]]),S.Matrix([[1,0,I],[0,2,1],[1-I,3,2]])]
marks=[1,2,4]; base=8; checks=0
for b in [False,True]:
    Rs=[W.conjugate() if b else W for W in Ws]
    for J in range(16):
        if not (base&J): continue
        def leg(i,R):return {1<<a:R[i,a] for a in range(3) if R[i,a]!=0}
        X=[r for r,m in zip(Rs,marks) if m&~J==0]
        A=sum(X,S.zeros(3))
        p={}
        for i,j,rx,ry in product(range(3),range(3),X,X):
            p=add(p,scale(exterior_mul(leg(i,rx),leg(j,ry)),K[i,j]/2))
        assert p==line(A.T*K*A)
        checks+=1
        q={}
        for X,Y in product(X,X):
            q=add(q,line(X.T*K*Y))
        assert q==p
        checks+=1
# A non-skew local matrix must be read via antisymmetrization; repeated slot zero.
M=S.Matrix([[4,1,2],[3,5,1],[I,0,6]])
assert line(M)==line((M-M.T)/2) and all(k.bit_count()==2 for k in line(M)); checks+=2
# Complex unitary basis realization with nontrivial symmetric color pairing.
C=S.Matrix([[1,I,0],[I,1,0],[0,0,S.sqrt(2)]])/S.sqrt(2)
J=S.simplify(C*C.T); Ki=S.Matrix([[1,I,3],[0,5,2],[-1,2*I,1]])
rots=[S.eye(3),S.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),S.Matrix([[1,0,0],[0,0,-1],[0,1,0]])]
s=S.symbols("s")
for a,b in product(rots,repeat=2):
    g=S.simplify(C*a*C.H); h=S.simplify(C*b*C.H)
    ht=s*Ki*J.inv(); hf=s*J*Ki
    assert S.simplify(g*(s*Ki)*h.T*J.inv()-g*ht*h.H)==S.zeros(3)
    assert S.simplify(J*g.conjugate()*(s*Ki)*h.conjugate().T-g*hf*h.H)==S.zeros(3)
    # the exact transformed transports are analytic linear in s, not its conjugate
    assert not ht.has(S.conjugate(s)) and not hf.has(S.conjugate(s))
    checks+=3
# Two ordered input representations; total auxiliary tariff factor at most 2 sqrt(3).
for mat in [J,J.inv()]:
    for i in range(3):
        assert S.simplify(sum(S.Abs(mat[i,j]) for j in range(3)))<=S.sqrt(3)
        assert S.simplify(sum(S.Abs(mat[j,i]) for j in range(3)))<=S.sqrt(3)
        checks+=2
print(f"PASS: {checks} exact checks of ordered Ride splitting, skew half sum, both complex-linear color receivers and finite tariff")
