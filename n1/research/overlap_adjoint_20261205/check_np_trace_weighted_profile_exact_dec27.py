"""Exact finite weighted-square, ratio and mixed profile derivative identities."""
import sympy as S
from random import Random
r=Random(327)
def mat(m,n):return S.Matrix(m,n,lambda i,j:S.Rational(r.randint(-4,4),r.randint(1,4)))
def diag(n):return S.diag(*[S.Rational(r.randint(-3,3),r.randint(1,4)) for i in range(n)])
def sc(x,y):return (x.T*y)[0]
for rep in range(10):
 M=mat(5,3);N=mat(4,3);e=mat(5,1);e0=mat(3,1);v0=mat(3,1)
 Hi=diag(5);Ho=diag(3);HN=diag(4);v=M*v0;w=N*v0
 # six families: fine/noise summed into one; actual coarse residual expanded separately
 # derive from source Eq(10.9) with residual e-Mv0, val e0 and mismatch/defect linear
 D=(sc(e,Hi*e)-sc(e0,Ho*e0))/2
 # donor signs specified in note, direct expand component-wise:
 E=(sc(e-v,Hi*(e-v))-sc(e0,Ho*e0))/2+sc(Ho*v0,e0)+sc(Ho*v0,M.T*e-e0)-sc(v0,Ho*v0)/2+sc(w,HN*w)/2+sc(Ho*v0,(S.eye(3)-M.T*M-N.T*N)*v0)/2
 rhs=sc(e,(M*Ho-Hi*M)*v0)+sc(v,(Hi*M-M*Ho)*v0)/2+sc(w,(HN*N-N*Ho)*v0)/2
 assert S.simplify(E-D-rhs)==0
 L=mat(5,3);Q=mat(3,3);A=L.T*L;C=Q.T*Q+S.eye(3)
 H=diag(3);Hr=diag(5);W=(H*C.inv()+C.inv()*H)/2
 X=S.Matrix(3,3,lambda j,k:(H[j,j]+H[k,k])*(C.inv()-A)[j,k]/2+sum(((H[j,j]+H[k,k])/2-Hr[i,i])*L[i,j]*L[i,k] for i in range(5)))
 assert W-L.T*Hr*L==X
 # disjoint diagonal profiles mixed covariance precision derivative at ε=η=0
 F=S.diag(1,0,0);G=S.diag(0,2,3);b=S.Integer(7);eps,eta=S.symbols('eps eta')
 scale=S.diag(*[S.sqrt(1+(eps*F[i,i]+eta*G[i,i])/b) for i in range(3)])
 precision=b*scale*C.inv()*scale
 mixed=precision.diff(eps).diff(eta).subs({eps:0,eta:0})
 assert mixed==(F*C.inv()*G+G*C.inv()*F)/(4*b)
print("PASS 10 exact rational weighted-square, ratio, disjoint mixed-precision identities")
