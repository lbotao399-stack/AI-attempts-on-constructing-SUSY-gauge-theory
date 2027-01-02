import sympy as s
from itertools import product
I=s.I
g=[s.Matrix(z) for z in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
G=s.diag(1,1,-1,-1);J=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,1],[-1,0]])); C=G*J
# use formal x=b/lambda and y=sin q/lambda with x²+4y²=1 via rational circle parameter.
for h in [s.Rational(1,10),s.Rational(1,20)]:
 x=(h*h-1)/(1+h*h); y=h/(1+h*h)
 assert x*x+4*y*y==1
 for eta in product((-1,1),repeat=4):
  A=G*(x*s.eye(4)+I*y*sum((z*g[i] for i,z in enumerate(eta)),s.zeros(4)))
  Am=G*(x*s.eye(4)-I*y*sum((z*g[i] for i,z in enumerate(eta)),s.zeros(4)))
  P=(s.eye(4)+A)/2;Pm=(s.eye(4)+Am)/2; Q=s.eye(4)-P;Qm=s.eye(4)-Pm
  assert (P*J-J*Pm.T).applyfunc(s.expand)==s.zeros(4)
  assert (P*G*P-x*P).applyfunc(s.expand)==s.zeros(4)
  true=-Q*C*Qm.T; false=-Pm.T*C*P
  t1=Q*J;t2=J*P
  assert (true-x*t1).applyfunc(s.expand)==s.zeros(4)
  assert (false+x*t2).applyfunc(s.expand)==s.zeros(4)
  # each spin block rank2, color replication 3; original normalization /12.
  read=3*(s.trace(t1.H*true)-s.trace(t2.H*false))/12
  assert s.expand(read)==x
print('32 exact signed paired spin/color configurations; normalized mass slope b/(lambda*t_q) PASS')
