from hashlib import sha256
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from collections import Counter
import sympy as s
from json import dumps
pins={'/tmp/ward-N36-two-line-bypass.2xMCJf/proof.md':'3c9b08c8df0944b2fb67badbdec33a1386faa137f1d3259dca3c2cb8f13ae4f3',
'/tmp/ward-N36-extensive-link.ckEKkD/proof.md':'256c010a939d37ce35571a3890db121fffe93b4920423c40cafa0659a528290c'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
I=s.I;O=s.zeros(2);eye=s.eye(4);g0=s.diag(1,1,-1,-1)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[O.row_join(I*T).col_join((-I*T).row_join(O))for T in pauli]
P=(eye+g0)/2;M=eye-P
steps=[(i,j) for i in range(3) for j in (-1,1)]
A,B=s.symbols('A B');count=Counter();s1=s2=0
for (i,p),(j,q) in product(steps,repeat=2):
 same=p*q if i==j else 0
 U=(eye+p*g[i])/2
 V=(eye+q*g[j])/2
 T=V*P*U
 t1=s.trace(T);t2=s.trace(g0*T)
 assert t1==s.Rational(1+same,2) and t2==s.Rational(1-same,2)
 xx=((p if i==0 else 0)+(q if j==0 else 0))%4
 coeff=(A,B,B,A)[xx]
 count[same,coeff]+=1
 s1+=coeff*t1;s2+=coeff*t2
 if same==-1:
  assert P*V*M*U*P==-P/4
  assert s.trace(P*V*M*U)==s.trace(P*U*M*V)==-s.Rational(1,2)
assert dict(count)=={(-1,A):6,(1,A):4,(1,B):2,(0,A):16,(0,B):8}
assert s1==12*A+6*B and s2==14*A+4*B
eta=F(1,200);e=2*eta/(1+eta**2);A=-2*e+4*e**3;B=2*e
assert 0<e<F(1,2) and A<0 and 12*A+6*B<0 and 14*A+4*B<0
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m
 C1=a**-14*A*(12*A+6*B)+A*A*a**-36
 C2=a**-14*A*(14*A+4*B)+A*A*a**-36
 assert C1>0 and C2>0
 out.append(dict(m=str(m),d1=float(-C1/2),d2=float(-C2/2),returns_only_d2=float(-3*A*A*a**-14-A*A*a**-36/2)))
print(dumps(dict(scope='36 original mixed-time two-hop incidence coefficients only',returns=6,straight=6,orthogonal=24,
 shapes=['A(12A+6B)','A(14A+4B)'],centered_sums=out),sort_keys=True))
