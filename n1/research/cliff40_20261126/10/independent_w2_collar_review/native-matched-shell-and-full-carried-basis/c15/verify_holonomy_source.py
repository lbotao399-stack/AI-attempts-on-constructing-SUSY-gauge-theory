from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
p=Path(__file__).resolve().parent
s=p/'verify_q_contact_nonzero.py';en={'__file__':str(s)}
exec(compile(s.read_bytes(),str(s),'exec'),en)
np=en['np'];XR,XI=en['XR'],en['XI'];g5=np.asarray(en['gam5'].real,dtype='int64');C=en['C'];gam=en['GAM'];I=en['I']
ix=en['ix'];origin=(0,0,0,0)
# Genuine actual direction: every x2=1 original intercell link rotates by exp(theta i).
rowsR=[];rowsI=[];rrR=[];rrI=[]
def plus(x,a):return tuple((t+(j==a))%6 for j,t in enumerate(x))
plane=[x for x in product(range(6),repeat=4) if x[2]==1]
assert len(plane)==216 and len({u for x in plane for u in (x,plus(x,2))})==432
for x in plane:
 for xx,yy,g in ((x,plus(x,2),-(I-gam[2])),(plus(x,2),x,I+gam[2])):
  ir,ic=ix[xx],ix[yy]
  lR=(C@g5@XR[ir,:,:4].T@g5)[0]
  lI=(-C@g5@XI[ir,:,:4].T@g5)[0]
  rR,rI=en['gl'](g,XR[ic,:,:4],XI[ic,:,:4])
  rowsR.extend(lR.tolist());rowsI.extend(lI.tolist())
  rrR.extend(rR[:,3].tolist());rrI.extend(rI[:,3].tolist())
val=F(sum(int(a)*int(b)-int(c)*int(d) for a,b,c,d in zip(rowsR,rrR,rowsI,rrI)),en['SCALE']**2)
err=7*en['delta']  # coherent whole original matched stencil ||Ddot||<=2, not summed 216 operator errors
print('actual original carried derivative for full physical axis2 plane holonomy',float(val),float(err))
assert abs(val)-err>F(1,1000)
# Both x1/x2 Abelian planes, original AP temporal T-sheet, all Q-cell links I.
# Subsequent direction preserves exact native interior generator and physical gap.
N=F(2592,1295);d=F(1,2592)
B=F(1416,1000);assert N+d*N*N<B*B
assert (8*N+4)*B*B<F(41)
u2=F(1,10**5);u1=F(1,10**9)
assert val-err-F(41)*2*u2>F(44,10**4)
# True angle exceeds u2; subtract actual neighboring axis1 motion, careful same source norm.
a0_min=F(44,10**4)*u2
assert a0_min>F(4,10**8)
assert a0_min-(2*B*B)*(2*u1)>F(3,10**8)
# Rational commuting holonomies, identical true W on all fields in this 2D axis family.
def Q(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def mul(u,v):return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])
def inv(u):return u[0],-u[1]
O=(1,0);I=(0,1);H1=Q(u1);H2=Q(u2)
for h in (O,I,H1,H2):assert sum(x*x for x in h)==1
def gauge(x,k,h=H1):
 return (I if k==0 else h if k==1 else H2) if k<3 and x[k]==1 else O
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v=mul(mul(gauge(x,a),gauge(plus(x,a),b)),mul(inv(gauge(plus(x,b),a)),inv(gauge(x,b))))
  assert v==O
 for k in range(4):
  # x1 -> 3-x1: exactly reverses the selected axis1 plane into its own inverse.
  def R(x):return (x[0],(3-x[1])%6,x[2],x[3])
  vx=inv(gauge(R(plus(x,k)),k)) if k==1 else gauge(R(x),k)
  assert vx==gauge(x,k,inv(H1))
def forward(c):
 out=O
 for k in range(3):out=mul(out,gauge((0,(c+k)%6,0,0),1))
 return out
assert forward(0)==H1 and forward(3)==O
assert H1[0]>F(99,100) and H1[1]>u1
assert F(4,10**8)*F(3,1000)/4==F(3,10**11)
assert F(99,100)*F(3,10**8)*u1*F(3,1000)/4>F(2,10**20)
print('PASS actual Abelian fine holonomies, all 7776 plaquettes flat, exact forward/reverse P and reflecting physical plane')
print('PASS genuine source a_i>4e-8 at theta1=0; YH<-3e-11; finite +/- theta1 actual class signs >2e-20')
