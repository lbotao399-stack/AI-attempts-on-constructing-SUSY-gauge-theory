from itertools import product
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from json import dumps
import sympy as s
p=Path('/tmp/ward-N36-mixed-pair-allorders.6LBtbo/proof.md')
assert sha256(p.read_bytes()).hexdigest()=='32fc8bfc8825fab4dd0984f6f73a6ea8df0d53d4f94c91a5bc4f0eb4de8f98da'
I=s.I;O=s.zeros(2);eye=s.eye(4);g0=s.diag(1,1,-1,-1)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[O.row_join(I*T).col_join((-I*T).row_join(O))for T in pauli]
steps=[(i,j)for i in range(3)for j in (-1,1)]
Q={(i,j):(eye+j*g[i])/2 for i,j in steps};P=(eye+g0)/2
for (i,j),M in Q.items():assert M*Q[i,-j]==s.zeros(4)
A,B=s.symbols('A B');count=[];log=[]
for early in (1,3):
 n=0;t1=t2=0;hist=Counter()
 for seq in product(steps,repeat=4):
  x=(0,0,0);seen={x}
  for i,j in seq:
   z=list(x);z[i]+=j;x=tuple(z);seen.add(x)
  if len(seen)!=5:continue
  assert all(max(map(abs,z))<=4 for z in seen)
  n+=1;T=eye
  for k,d in enumerate(seq):
   if k==early:T=P*T
   T=Q[d]*T
  c1,c2=s.expand(s.trace(T)),s.expand(s.trace(g0*T))
  h=(A,B,B,A)[x[0]%4];t1+=h*c1;t2+=h*c2
  hist[str(h),str(c1),str(c2)]+=1
 assert n==726
 assert t1==80*A+88*B and t2==54*A+48*B
 count.append(n);log.append(sorted((*k,n)for k,n in hist.items()))
assert log[0]==log[1]
eta=F(1,200);e=2*eta/(1+eta*eta);A=-2*e+4*e**3;B=2*e
assert A<0 and 80*A+88*B>0 and 54*A+48*B<0
lo,hi=F(4)-F(1,2592),F(4)+F(1,2592)
def pair_over_a14(a):
 y=a**-12; x=1/a; t=y*y/4
 ret1=A*A*2*y/3*(t+6*t*t+2*t**3+3*t**5)
 ret2=ret1+A*A*x*x*y*(1+2*t*t/3+2*t**3+t**4/3)
 return (A*(12*A+6*B)+6*ret1*a**14,A*(8*A+4*B)+6*ret2*a**14)
b1,b2=pair_over_a14(lo);v1,v2=pair_over_a14(hi)
# Once a^-14 removed, all remaining a powers are nonpositive, proven in formula.
assert b1>v1>0 and b2>v2>0
weight=[abs(2*A*(80*A+88*B)),abs(2*A*(54*A+48*B))]
caps=[
 (weight[0]*hi**-2/b1,weight[0]*lo**-2/v1),
 (weight[1]*hi**-2/b2,weight[1]*lo**-2/v2)]
assert F('0.166')<caps[0][0]<=caps[0][1]<F('0.168')
assert F('0.074')<caps[1][0]<=caps[1][1]<F('0.076')
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m
 out.append(dict(m=str(m),both_splits_d1=float(-a**-16*A*(80*A+88*B)),
 both_splits_d2=float(-a**-16*A*(54*A+48*B))))
print(dumps(dict(scope='original all orders within each selected tree, no full exterior',counts=count,
 amplitude=out,exact_ratio_envelope_display=[[float(x)for x in z]for z in caps]),sort_keys=True))
