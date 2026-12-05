"""Exact GW-circle trace contact and real Pfaffian ratio identities on rational fixtures."""
import sympy as s
n=8
J=s.Matrix([[0,1],[-1,0]])
I=s.eye(n)
gamma=s.diag(1,1,1,1,-1,-1,-1,-1)
C=s.diag(J,J,-J,-J)
P=s.diag(1,1,0,0,1,1,0,0)
idx=[0,1,4,5]
e=s.eye(4)
count=0
for a in range(1,7):
 for b in range(1,6):
    R=s.eye(4)
    for r,(i,j) in [(s.Rational(a,8),(0,2)),(s.Rational(b,10),(1,3)),(s.Rational(a+b,25),(0,1))]:
       M=s.eye(4);c=(1-r*r)/(1+r*r);v=2*r/(1+r*r)
       M[i,i]=M[j,j]=c;M[i,j]=v;M[j,i]=-v;R=R*M
    S=s.kronecker_product(R*s.diag(1,1,-1,-1)*R.T,s.eye(2))
    D=(I+gamma*S)/2
    assert D+D.T==2*D.T*D and D.T*C==C*D;count+=2
    for m in (s.Rational(1,7),s.Rational(4,9),s.Integer(1)):
        A=(1-m)*D+m*I
        AI=A.inv()
        real=(AI+AI.T)/2
        assert real==(I+m*(A.T*A).inv())/(1+m);count+=1
        assert s.trace(P*AI)/2==(len(idx)+m*s.trace(P*(A.T*A).inv()*P))/(2*(1+m));count+=1
    K=D.inv().extract(idx,idx)-e
    assert K.T==-K
    assert gamma.extract(idx,idx)*K*gamma.extract(idx,idx)==-K
    count+=2
    for d in (s.Rational(1,12),s.Rational(11,23)):
        lhs=(e+d*(e+K)).det()**2
        rhs=(1+d)**(2*len(idx))*(e+(d/(1+d))**2*K.T*K).det()
        assert lhs==rhs;count+=1
print(count,'exact reference trace contact and local overlap vacuum ratio assertions')
