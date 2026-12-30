"""Exact symbolic arbitrary complex q,r spin block polynomial, plus determinant t(w)."""
import sympy as s,itertools
import protected_fierz as F
mat=lambda x:s.Matrix([[int(v.real)+s.I*int(v.imag) for v in row] for row in x])
q=s.Matrix(2,2,s.symbols('q0:4'));r=s.Matrix(2,2,s.symbols('r0:4'));p=s.zeros(4);p[:2,2:]=q;p[2:,:2]=r
B=[mat(F.CM@g@F.G5) for g in F.GAMMA];Bp=mat(F.CM@npdiag) if False else mat(F.CM@((F.G5+__import__('numpy').eye(4))/2));Bm=mat(F.CM@((__import__('numpy').eye(4)-F.G5)/2))
def K(a,b):return -s.Rational(1,2)*sum(a[i,j]*b[k,l]*p[i,k]*p[j,l] for i,j,k,l in itertools.product(range(4),repeat=4))
assert s.expand(K(Bp,Bm)-q.det())==0 and s.expand(K(Bm,Bp)-r.det())==0
N=sum(K(b,b)for b in B);assert s.expand(N+2*(q.det()+r.det())-2*(q-r.T).det())==0
w=s.symbols('w0:4',real=True);x=sum((w[i]*mat(F.TV[i]) for i in range(4)),s.zeros(2));assert s.expand(x.det()-sum(a*a for a in w))==0
print('PASS exact arbitrary q,r polynomial: canonical K+-=det q, K-+=det r, ΣAA+2(K+-+K-+)=2det(q−r^T); det(t·w)=Σw².')
