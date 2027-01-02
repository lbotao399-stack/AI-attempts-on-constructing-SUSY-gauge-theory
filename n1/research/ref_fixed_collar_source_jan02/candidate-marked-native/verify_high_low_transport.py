import sympy as s
from fractions import Fraction as f
I=s.I; eye=s.eye(2)
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def dot(X,Y):return s.simplify(s.trace(X*Y)/2)
def su2(a,b,c,d):return a*eye+I*(b*P[0]+c*P[1]+d*P[2])
T=su2(f(3,5),f(4,5),0,0)
S=[su2(f(5,13),0,f(12,13),0),su2(f(7,25),0,0,f(24,25))]
F=[P[0]+2*P[1],3*P[2]-P[0]]
a=[f(2,7),f(-3,5)]; b=[f(1,3),f(5,4)]
X=sum((a[i]*S[i]*F[i]*S[i].H for i in range(2)),s.zeros(2))
Y=sum((b[i]*S[i]*F[i]*S[i].H for i in range(2)),s.zeros(2))
assert dot(T*X*T.H,T*Y*T.H)==dot(X,Y)
Z=sum(a[i]*b[j]*dot(F[i],S[i].H*S[j]*F[j]*S[j].H*S[i]) for i in range(2) for j in range(2))
assert dot(X,Y)==Z
# Root-fixed compact fine derivative of shared transport. Its
# effect on the contracted low-low marker vanishes exactly.
K=I*P[1]
dX=K*T*X*T.H-T*X*T.H*K
dY=K*T*Y*T.H-T*Y*T.H*K
assert s.simplify(dot(dX,T*Y*T.H)+dot(T*X*T.H,dY))==0
p,q,lp,lq=s.symbols('p q lp lq')
assert s.expand((p-lp)*q+lp*(q-lq)+lp*lq-p*q)==0
print("PASS exact common SU2 fine transport cancellation, oriented coarse transporter, differentiated contracted low mark, high/low algebra")
