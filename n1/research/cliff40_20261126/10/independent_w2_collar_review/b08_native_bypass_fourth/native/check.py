from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from math import comb
from json import dumps
import sympy as s
f=Path('/tmp/ward-N36-two-line-bypass.2xMCJf/proof.md')
assert sha256(f.read_bytes()).hexdigest()=='3c9b08c8df0944b2fb67badbdec33a1386faa137f1d3259dca3c2cb8f13ae4f3'
H=s.Matrix([[0,1],[1,0]]);O=s.zeros(2);i=s.I
g0=s.diag(1,1,-1,-1);g1=O.row_join(i*H).col_join((-i*H).row_join(O))
I=s.eye(4);P=(I+g0)/2;M=I-P;Q=(I+g1)/2;R=I-Q
x,y,z=s.symbols('x y z',nonzero=True)
G=s.zeros(16)
for w in range(4):G[w*4:(w+1)*4,w*4:(w+1)*4]=x*I
G[:4,4:8]=y*z*M;G[4:8,:4]=y/z*P
G[8:12,12:]=y*M;G[12:,8:12]=y*P
V0=s.zeros(16);V1=s.zeros(16)
V0[:4,8:12]=-R;V0[8:12,:4]=-Q
V1[4:8,12:]=-R;V1[12:,4:8]=-Q
A=G*V0;B=G*V1
assert (A*A).applyfunc(s.simplify)==(B*B).applyfunc(s.simplify)==s.zeros(16)
T=(A*B+B*A).applyfunc(s.simplify);J=(T*T).applyfunc(s.simplify)
def eq(a,b):assert s.factor(a-b)==0
eq(s.trace(T),-y**2*(z+1/z));eq(s.trace(J),y**4*(z**2+1/z**2)/4)
q=(T*G)[4:8,:4];r=(J*G)[4:8,:4]
eq(s.trace(q),-y**3/(2*z**2));eq(s.trace(g0*q),x*x*y-y**3/(2*z**2))
eq(s.trace(r),y**5/(8*z**3));eq(s.trace(g0*r),-x*x*y**3*z/4+y**5/(8*z**3))
t=s.symbols('t');c=2*t*t-1
C1=1+2*c;C2=1+2*(2*c*c-1);C3=1+2*(4*c**3-3*c)
def H(f):
 return sum(F(int(b))*F(comb(2*k,k),(k+1)*4**k)for (j,),b in s.Poly(f,t).terms()if j%2==0 for k in [j//2])
assert [H(f) for f in [C1,C3,C1*C2,C1**3]]==[0,1,-1,1]
assert (H(C3)-2*H(C1*C2)+2*H(C1**3)-H(C1*C2))/3==2
amin=F(4)-F(1,2592)
assert amin**-46/4 < F(1,2**93) and F(3,2)*amin**-24 < F(1,2**47)
eta=F(1,200);e=2*eta/(1+eta**2);Fsrc=-2*e+4*e**3
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m
 out.append([str(m),float(-Fsrc**2*a**-60/8)])
print(dumps(dict(order=[2,2],both_centered_coefficients='-F^2 a^-60 / 8',whole_exterior=False,
 relative_caps=['2^-47','2^-93'],numeric_d4=out),sort_keys=True))
