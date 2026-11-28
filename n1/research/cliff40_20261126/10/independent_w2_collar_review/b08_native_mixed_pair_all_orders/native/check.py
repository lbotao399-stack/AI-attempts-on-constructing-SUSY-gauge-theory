from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from json import dumps
import sympy as s
pins={'/tmp/ward-N36-bypass-all-orders.9kUkv3/proof.md':'ad20b84c059e885d25110bb0d7bd2def8d0f1c56603c0e7f4a2d2d1531f14132',
 '/tmp/ward-N36-neighbor-bypass-sum.d9xssH/proof.md':'d654ac9c261e501074112b3c88537b450f852d2ff5ef000d8ae77067aac4b4ce'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
# Actual endpoint spin matrices for one color eigenvalue with independently variable
# even-line adjoint phases. Geometry identities are checked before their average.
I=s.I; O=s.zeros(2); g0=s.diag(1,1,-1,-1);U=s.eye(4)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[O.row_join(I*T).col_join((-I*T).row_join(O))for T in pauli]
P=(U+g0)/2;M=U-P
x,y,r,v=s.symbols('x y r v',nonzero=True)
G=s.zeros(24)
for j in range(6): G[j*4:(j+1)*4,j*4:(j+1)*4]=x*U
for k,q in enumerate([r,1,v]):
 j=k*8; G[j:j+4,j+4:j+8]=y*q*M;G[j+4:j+8,j:j+4]=y/q*P
A=s.zeros(24); B=s.zeros(24)
# original p=e1 opening x-y at t0 and q=e2 y-z at t11
A[:4,8:12]=-(U-g[0])/2; A[8:12,:4]=-(U+g[0])/2
B[12:16,20:24]=-(U-g[1])/2; B[20:24,12:16]=-(U+g[1])/2
A=G*A; B=G*B;Z=s.zeros(24)
assert all(w.applyfunc(s.factor)==Z for w in [A*A,B*B,A*B*A,B*A*B])
T=((A*B+B*A)*G)[20:24,:4]
assert s.factor(s.trace(T)-x*x*y/2)==s.factor(s.trace(g0*T)-x*x*y/2)==0
a0=F(1,200);e=2*a0/(1+a0*a0);A=-2*e+4*e**3;B=2*e
assert A<0<B and 12*A+6*B<0 and 8*A+4*B<0
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m;x=1/a;y=a**-12;t=y*y/4
 ret1=A*A*2*y/3*(t+6*t*t+2*t**3+3*t**5)
 ret2=ret1+A*A*x*x*y*(1+2*t*t/3+2*t**3+t**4/3)
 C1=x*x*y*A*(12*A+6*B)+6*ret1
 C2=x*x*y*A*(8*A+4*B)+6*ret2
 assert C1>0 and C2>0 and -A*B*x*x*y/4>0
 out.append(dict(m=str(m),d1_pair_sum=float(-C1/2),d2_pair_sum=float(-C2/2),
   one_opposite_d1_d2=float(-A*B*x*x*y/4),all_B_subset_d1=float(-3*A*B*x*x*y),
   all_B_subset_d2=float(-2*A*B*x*x*y)))
print(dumps(dict(nonreturns=30,returns=6,pair_sum_all_orders=True,three_line_vacuum_Pf_ratio=1,
 sum=out,scope='selected support-size-two incidence only; no exterior or Ward sign'),sort_keys=True))
