import math,numpy as np
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
f=math.factorial
comb=math.comb
Float=np.longdouble
F=lambda x: Float(str(x))
def rat(a,b=1):return F(a)/F(b)
def prod(a,b): return np.convolve(a,b)
def dprod(a,b): return prod(a[0],b[0]),prod(a[0],b[1])+prod(a[1],b[0])
P=np.zeros((49,49),dtype=Float); Pk=P.copy()
C48=[comb(48,i) for i in range(49)]
for n in range(25):
 for j in range(13):
  d=n+2*j
  for k in range(n+1):
   v=np.zeros(49,dtype=Float)
   for a in range(k+j,k+j+49-d):v[a]=rat(comb(48-d,a-k-j),C48[a])
   z=rat(2**n*16**j*comb(n,k),f(n)*f(2*j+1))
   p=z*np.outer(v,v);P+=p;Pk+=d*p
h=[np.array([[Float(1)]])]
for q in range(24):
 B=np.zeros((q+2,q+2),dtype=Float)
 for i,j,z in ((0,0,16),(0,1,20),(1,0,20),(1,1,8)):
  B[i:i+q+1,j:j+q+1]+=z*h[-1]
 h.append(B)
H=np.zeros((25,25),dtype=Float);Hk=H.copy()
for n in range(25):
 for j in range(n//2+1):
  d=n-2*j;T=np.zeros((25,d+1),dtype=Float)
  for a in range(25):
   for i in range(d+1):
    if i+j<=a<=24-j:
     T[a,i]=rat(comb(24-i-2*j,a-i-j),comb(24,a))
  z=rat(comb(n,2*j)*64**j,4**n*f(n)*f(n+1)*(2*j+1))
  p=z*(T@h[d]@T.T);H+=p;Hk+=2*n*p
Fv=np.zeros(25,dtype=Float);Fk=Fv.copy()
for n in range(25):
 for j in range(n+1):
  z=rat(comb(n,j)*36**(n-j)*28**j,4**n*f(n)*f(n+1))
  Fv[j]+=z;Fk[j]+=2*n*z
exp=np.array([rat(4**n,f(n)) for n in range(49)],dtype=Float)
w=(exp,exp*np.arange(49))
for _ in range(4):w=dprod(w,(Fv,Fk))
assert len(w[0])==145
# Beta(3/2,3/2) exact recurrence: moments E[t^i(1-t)^j].
@lru_cache(None)
def beta(i,j):
 if i: return beta(i-1,j)*rat(2*i+1,2*(i+j+2))
 if j: return beta(0,j-1)*rat(2*j+1,2*(j+2))
 return Float(1)
M=np.empty((49,25),dtype=Float);Mk=M.copy()
for i,j in product(range(49),range(25)):
 b=np.array([beta(i+j+k,72-i-j) for k in range(145)],dtype=Float)
 z=F(comb(48,i))*F(comb(24,j))
 M[i,j]=z*(w[0]@b);Mk[i,j]=z*(w[1]@b)
A=P@M@H
K=Pk@M@H+P@Mk@H+P@M@Hk
assert np.all(A>0) and np.all(K>0)
assert np.min(A)>1e6 and np.max(K)<1e13
# Rounded center to exact rational; conservative 1e-12 relative original positive
# arithmetic pad is much larger than bounded longdouble op depth.
def Qv(n):return Q(np.format_float_scientific(n, unique=False, precision=20))
C={(i,j):(Qv(A[i,j]),Qv(K[i,j])-3*Qv(A[i,j])) for i,j in product(range(49),range(25))}
D=C.copy();rank=[]
best=min((np.max(np.abs(A-np.outer(A[:,j],A[i,:])/A[i,j])/A),i,j) for i,j in product(range(49),range(25)))
print('optimized actual rank1 pivot',best)
for r in range(1,6):
 i,j=(best[1],best[2]) if r==1 else max(D,key=lambda p:abs(D[p][0]))
 U=[D[(s,j)] for s in range(49)]
 a,b=D[(i,j)]
 V=[(D[i,t][0]/a,(D[i,t][1]-D[i,t][0]*b/a)/a) for t in range(25)]
 rank.append((U,V))
 D={(s,t):(D[s,t][0]-U[s][0]*V[t][0],D[s,t][1]-U[s][1]*V[t][0]-U[s][0]*V[t][1]) for s,t in D}
 ve=max(abs(D[k][0])/C[k][0] for k in D)
 ke=max(abs(D[k][1])/C[k][0] for k in D)
 print('rank',r,'pivot',i,j,'errors',float(ve),float(ke))
 if r==3:break
print('shape',A.shape,'A range',float(np.min(A)),float(np.max(A)),'normalized k range',float(np.min(K/A)-3),float(np.max(K/A)-3))
print('corner odds',float(A[0,0]*A[-1,-1]/(A[-1,0]*A[0,-1])))
# Check fixed native rational anchor using direct Bernstein insertion; scale exp3.
v=np.array([rat(comb(48,i)*4**i,5**48) for i in range(49)],dtype=Float)
u=np.array([rat(comb(24,i)*4**i,5**24) for i in range(25)],dtype=Float)
print('independent exact-limb anchor comparison',float(v@A@u/np.exp(Float(3))),float(v@(K-3*A)@u/np.exp(Float(3))))

S=np.array([rat(10**j,f(j)) for j in range(49)],dtype=Float)
m=np.empty((97,49),dtype=Float);mk=m.copy()
for i,j in product(range(97),range(49)):
 q=np.array([beta(i+j+k,144-i-j) for k in range(49)],dtype=Float)
 z=F(comb(96,i))*F(comb(48,j))
 m[i,j]=z*(S@q);mk[i,j]=z*((S*np.arange(49))@q)
R=m@P
Rk=mk@P+m@Pk-6*R
RQ=[[Qv(R[i,j]) for j in range(49)] for i in range(97)]
RKQ=[[Qv(Rk[i,j]) for j in range(49)] for i in range(97)]
A3=[]
import json,gzip,base64
wire={}
comb48=[comb(48,i) for i in range(49)];comb96=[comb(96,i) for i in range(97)]
for i,j in product(range(3),range(3)):
 a,aa=zip(*rank[i][0]);b,bb=zip(*rank[j][0])
 U=[Q(0)]*97;V=U.copy()
 for x,y in product(range(49),range(49)):
  c=Q(comb48[x]*comb48[y],comb96[x+y])
  U[x+y]+=c*a[x]*b[y];V[x+y]+=c*(aa[x]*b[y]+a[x]*bb[y])
 w=[(sum(U[h]*RQ[h][k] for h in range(97)),sum(V[h]*RQ[h][k]+U[h]*RKQ[h][k] for h in range(97))) for k in range(49)]
 def ev(vals):
  x=Q(4,5);a=b=Q(0);D=len(vals)-1
  for ii,(u,v) in enumerate(vals):
   c=comb(D,ii)*x**ii*(1-x)**(D-ii);a+=c*u;b+=c*v
  return a,b
 pad=Q('1e-12')
 werr=[(pad*sum(abs(U[h])*abs(RQ[h][k]) for h in range(97)),pad*sum((abs(V[h])+30*abs(U[h]))*abs(RQ[h][k]) for h in range(97))) for k in range(49)]
 def emit(q):
  E=10**32;a=q*E//1;b=-(-q*E//1)
  def fmt(u):
   s=str(abs(u)).zfill(33);return ('-' if u<0 else '')+s[:-32]+'.'+s[-32:]
  return fmt(a)+' '+fmt(b)
 def enclosure(q,e):
  def text(x):
   a=str(abs(x)).zfill(33);return ('-' if x<0 else '')+a[:-32]+'.'+a[-32:]
  F=10**32;return text((q-e)*F//1)+' '+text(-(-(q+e)*F//1))
 wire[f'if89-z{i}{j}.txt']='\n'.join(enclosure(a,e)+' '+enclosure(b,f) for (a,b),(e,f) in zip(w,werr))+'\n'
 a=ev(w);b=ev(rank[i][1]);c=ev(rank[j][1]);A3.append((a,b,c))
 print('Q shape control',i,j, 'both ranges', float(min(q[0] for q in w)),float(max(q[0] for q in w)), 'e^12 normalized anchor',float(a[0]*b[0]*c[0]))
V=sum(a[0]*b[0]*c[0] for a,b,c in A3)
K=sum(a[1]*b[0]*c[0]+a[0]*b[1]*c[0]+a[0]*b[0]*c[1] for a,b,c in A3)
print('rank9 full shared-even radial K0 actual ++z+ anchor',float(F(V.numerator)/F(V.denominator)/np.exp(Float(12))),float(F(K.numerator)/F(K.denominator)/np.exp(Float(12))))

for i,(_,V) in enumerate(rank):
 wire[f'if89-x{i}.txt']='\n'.join(emit(a)+' '+emit(b) for a,b in V)+'\n'
print('WIRE '+base64.b64encode(gzip.compress(json.dumps(wire).encode(),mtime=0)).decode())
