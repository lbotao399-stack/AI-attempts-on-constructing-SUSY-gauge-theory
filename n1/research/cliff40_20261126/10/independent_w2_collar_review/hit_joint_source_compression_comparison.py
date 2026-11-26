"""Exact complementary-source compression and #160 occupancy controls."""
from itertools import combinations
import sympy as s

def pf(A):
    n=A.rows
    if not n:
        return s.Integer(1)
    return s.simplify(sum((-1)**j*A[0,j]*pf(A.extract([k for k in range(1,n) if k!=j],[k for k in range(1,n) if k!=j])) for j in range(1,n))*-1)

def bounds(A, S, eps, levels):
    n,d=S.shape
    gram=s.simplify((S.H*S).det())
    assert gram>0
    Q=s.Matrix.hstack(*S.T.nullspace())
    M=A.H*A+eps**2*s.eye(n)
    v=s.simplify((Q.H*M*Q).det()/(Q.H*Q).det())
    P=S.conjugate()
    jac=s.simplify(M.det()*(P.H*M.inv()*P).det()/(P.H*P).det())
    assert v==jac
    aug = pf(A.row_join(S).col_join((-S.T).row_join(s.zeros(d))))
    a2=s.simplify(aug*s.conjugate(aug))
    assert a2**2<=gram**2*v
    if levels:
        nlow, sig=levels
        occ=0
        for k in range(d//2+1):
            w=sum(abs(S.extract(ls,range(d)).det())**2 for ls in combinations(range(n),d) if sum(i<nlow for i in ls)==2*k)
            b2=sum(s.prod(sig[j]**2 for j in range(len(sig)) if j not in ls) for ls in combinations(range(len(sig)),d//2) if sum(2*i<nlow for i in ls)==k)
            occ+=s.sqrt(w*b2)
        assert a2<=occ**2
        return s.simplify(occ**4),s.simplify(gram**2*v),a2
    return a2, s.simplify(gram**2*v)

J=s.Matrix([[0,1],[-1,0]])
sig=[s.Rational(1,10),s.Rational(1,5),s.Integer(1),s.Integer(3)]
A=s.diag(*(z*J for z in sig))
cases=[
    ([[0,0,-1,0,0,0,0,1],[0,0,0,0,-1,0,1,0]],-1),
    ([[0,0,0,1,0,1,1,0],[0,0,-1,0,0,0,0,0]],1),
]
for cols,sgn in cases:
    g,h,a=bounds(A,s.Matrix(cols).T,s.Rational(1,10000),(4,sig))
    assert (g-h)*sgn>0
    print('exact fourth-power comparison:', 'occupancy sharper' if sgn<0 else 'compression sharper')
e=s.eye(4)
v=e[:,0]-s.I*e[:,1]
A=v*e[:,3].T-e[:,3]*v.T
S=s.Matrix.hstack(s.conjugate(v),e[:,2])
a2,_=bounds(A,S,s.Integer(1),None)
Qwrong=s.Matrix.hstack(*S.H.nullspace())
M=A.H*A+s.eye(4)
wrong=(S.H*S).det()**2*(Qwrong.H*M*Qwrong).det()/(Qwrong.H*Qwrong).det()
assert a2==4 and s.simplify(wrong)<a2**2
print('exact complex control: using the unconjugated source span underbounds the true coefficient')
