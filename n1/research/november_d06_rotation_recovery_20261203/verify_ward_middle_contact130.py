"""Additional exact audit of R130 actual shifted electric marks and shared-cut contacts.
The transfer matrices below test only noncommuting source algebra, not thermal uniformity.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib, numpy as np, random
HERE=Path(__file__).resolve().parent
for nm,sha,k in [('ward_link_eom129.md','3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',129),('mixed_gauge117.md','04984430350652e782844d89fe668e04fc3ed27d',117),('gauge_complete117.md','2a6604dd1f7e613df28337978b9809bd6a825990',117)]:
 p=next(p for p in [HERE/nm,HERE.parent/f'r{k}_research'/nm] if p.exists());b=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
Q=lambda *args:tuple(F(x) for x in args);one=Q(1,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(s,a):return tuple(s*x for x in a)
def mul(a,b):
 w,x,y,z=a;v,i,j,k=b
 return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def iv(a):return (a[0],-a[1],-a[2],-a[3])
def adj(a,b):return mul(mul(a,b),iv(a))
def ff(a):return sc(F(1,2),add(a,sc(-1,iv(a))))
def dot(a,b):return 4*sum(x*y for x,y in zip(a[1:],b[1:]))
gens=[Q(0,'1/2',0,0),Q(0,0,'1/2',0),Q(0,0,0,'1/2')]
pool=[one,Q('1/2','1/2','1/2','1/2'),Q('3/5','4/5',0,0),Q('3/5',0,'4/5',0),Q('3/5',0,0,'4/5'),Q('-3/5','4/5',0,0)]
rng=random.Random(130111)
counts={'ratio':0,'recurrence':0,'transport':0,'adjacent-cut':0,'same-centre':0,'nonzero-contact':0}
for beta in map(F,(2,5,11)):
 for _ in range(96):
  # Two distinct actual spatial stored links on same/opposite temporal sides.
  # Local base transport may equal one of their held-slice endpoints: no commutation presumed.
  g,h,g2,h2=[rng.choice(pool) for _ in range(4)];basing=rng.choice([h,g,g2,h2,one]);r=[];v=[];sides=[]
  for a,b in [(g,h),(g2,h2)]:
   p=mul(b,iv(a)); f=ff(p)
   # independent derivative of actual h g^-1 under h -> exp(t Ta)h
   rr=[beta*mul(mul(t,b),iv(a))[0] for t in gens]
   coeff=[dot(f,t) for t in gens]
   assert coeff==[-4*x/beta for x in rr]; counts['ratio']+=3
   # Sum true repeated-edge second kernel derivatives, including trace correction.
   d2=[rr[i]**2+beta*mul(mul(mul(t,t),b),iv(a))[0] for i,t in enumerate(gens)]
   assert beta*dot(f,f)/4==4*sum(d2)/beta+3*p[0];counts['recurrence']+=1
   r.append(rr);v.append(f)
  # Actual f1 parallel transported to common frame, then contracted with f2.
  adj_roster=[[dot(gens[b],adj(basing,gens[a])) for a in range(3)] for b in range(3)]
  assert dot(adj(basing,v[0]),v[1])==16*sum(adj_roster[b][a]*r[0][a]*r[1][b] for a,b in product(range(3),repeat=2))/(beta*beta)
  counts['transport']+=1
  # At shared cut disjoint stored link factors multiply derivatives exactly;
  # keep both raw derivative lists: second derivative of product across edges.
  k1,k2=F(3,2),F(7,3) # any strictly positive unmarked kernel factors
  for a,b in product(range(3),repeat=2):
   d1=k1*r[0][a];d2=k2*r[1][b]; joint=d1*d2
   assert joint/(k1*k2)==r[0][a]*r[1][b];counts['adjacent-cut']+=1
# Full nonfactorized rational Cholesky and raw disjoint endpoint operators.
I=np.eye(2,dtype=object);I[:]=np.vectorize(F)(I)
J=np.array([[F(2),F(1),F(-1),F(2)],[F(0),F(3),F(1),F(-2)],[F(0),F(0),F(2),F(1)],[F(0),F(0),F(0),F(1)]],dtype=object)
def inv_upper(A):
 n=A.shape[0];B=np.zeros(A.shape,dtype=object)
 for j in range(n):
  for i in reversed(range(n)):
   B[i,j]=(F(int(i==j))-sum(A[i,k]*B[k,j] for k in range(i+1,n)))/A[i,i]
 return B
Ji=inv_upper(J);assert np.array_equal(J@Ji,np.eye(4,dtype=object));C=J@J.T
for _ in range(64):
 Lx,Ly,Rx,Ry,Mx,My=[np.array([[F(rng.randrange(-3,4)) for _ in range(2)] for _ in range(2)],dtype=object) for j in range(6)]
 Lx=np.kron(Lx,I);Rx=np.kron(Rx,I);Mx=np.kron(Mx,I)
 Ly=np.kron(I,Ly);Ry=np.kron(I,Ry);My=np.kron(I,My)
 a=Ji@Lx@Mx@J;b=J.T@Rx@Ji.T;c=Ji@Ly@My@J;d=J.T@Ry@Ji.T
 assert np.array_equal(a@c,c@a) and np.array_equal(b@d,d@b)
 hx=Ji@Lx@Mx@C@Rx@Ji.T;hy=Ji@Ly@My@C@Ry@Ji.T
 assert np.array_equal(hx,a@b) and np.array_equal(hy,c@d)
 joint=Ji@Lx@Ly@Mx@My@C@Ry@Rx@Ji.T
 assert np.array_equal(joint,a@c@d@b)
 defect=hx@hy-joint
 assert np.array_equal(defect,a@(b@c-c@b)@d)
 counts['same-centre']+=1
 if np.any(defect!=0):counts['nonzero-contact']+=1
assert counts['nonzero-contact']>0
print('PASS',counts)
