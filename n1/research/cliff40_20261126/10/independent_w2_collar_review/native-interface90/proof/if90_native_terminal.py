from fractions import Fraction as Q
import math,numpy as np
from itertools import product
from functools import lru_cache
F=lambda x:np.longdouble(str(x))
def rat(a,b=1):return F(a)/F(b)
bc=math.comb;fac=math.factorial
def od(j):
 r=1
 for i in range(1,j+1,2):r*=i
 return r
B=[bc(48,i) for i in range(49)]
@lru_cache(None)
def prim(l):
 X=np.zeros((49,49),dtype=np.longdouble);Y=X.copy()
 for n in range(25):
  for m in range(13):
   d=n+2*m
   for k in range(n+1):
    S=np.zeros(49,dtype=np.longdouble)
    for i in range(k+m,k+m+49-d):S[i]=rat(bc(48-d,i-k-m),B[i])
    z=rat(2**n*16**m*bc(n,k),fac(n)*2**m*fac(m)*od(2*l+2*m+1))
    a=z*np.outer(S,S);X+=a;Y+=(l+d)*a
 return X,Y
@lru_cache(None)
def beta(i,j):
 if i:return beta(i-1,j)*rat(2*i+1,2*(i+j+2))
 if j:return beta(0,j-1)*rat(2*j+1,2*(j+2))
 return F(1)
CB=np.array([F(bc(48,i)) for i in range(49)],dtype=np.longdouble)
CA=np.array([F(bc(96,i)) for i in range(97)],dtype=np.longdouble)
w=np.array([rat(10**j,fac(j)) for j in range(49)],dtype=np.longdouble);wk=np.arange(49)*w
P0,T0=prim(0)
def mat(l):
 A,Ak=prim(l);V=np.zeros((49*49,97),dtype=np.longdouble);Vk=V.copy()
 aa=A*CB[:,None];kk=Ak*CB[:,None]
 for i,j in product(range(49),range(49)):
  V[i*49+j]=np.convolve(aa[:,i],aa[:,j])/CA
  Vk[i*49+j]=(np.convolve(kk[:,i],aa[:,j])+np.convolve(aa[:,i],kk[:,j]))/CA
 M=np.zeros((97,49),dtype=np.longdouble);K=M.copy()
 for i,j in product(range(97),range(49)):
  m=np.array([beta(i+j+h+l,144-i-j+l) for h in range(49)],dtype=np.longdouble)
  z=CA[i]*CB[j]*4**l;M[i,j]=z*(w@m);K[i,j]=z*(wk@m)
 Q=M@P0;Qk=K@P0+M@T0
 C=V@Q;Ck=Vk@Q+V@Qk-8*C
 return C,Ck
M=[mat(l) for l in (0,1,2,3)]
for l,(C,K) in enumerate(M):
 print('full pos conditional shared-midpoint',l,C.shape,float(C.min()),float(C.max()),float((K/C).min()),float((K/C).max()))
 rows=[]
 for q in (.2,.5,.8,1.):
  v=np.array([F(bc(48,i))*F(q)**i*(1-F(q))**(48-i) for i in range(49)],dtype=np.longdouble)
  x=np.array([rat(bc(48,i)*4**i,5**48) for i in range(49)],dtype=np.longdouble)
  # centered 8 =3 primitive exp shifts +5 fixed-direct exp shift
  z=x@C.reshape(49,49,49).reshape(49,-1)@np.kron(x,v) / np.exp(F(8))*F(.8)**(2*l)
  zk=x@K.reshape(49,49,49).reshape(49,-1)@np.kron(x,v) / np.exp(F(8))*F(.8)**(2*l)
  rows.append((float(z),float(zk)))
 print('actual K_ell nodes (u_i=u_j=.6; q radial -.6,0,.6,1):',rows)
# Share the q-radial pivot basis over all 4 nonzero modes; divide each row
# by positive original row scale for pivot selection only. Judge actual
# uniform residual against positive full C coefficient entry and raw k dual.
C=np.vstack([v for v,k in M]);K=np.vstack([k for v,k in M]);G=[];UG=[]
D=C.copy();E=K.copy(); row=C.max(axis=1)
for r in range(1,11):
 i,j=np.unravel_index(np.abs(D/row[:,None]).argmax(),D.shape)
 q,p=D[i,j],E[i,j]
 U=D[:,j].copy();W=E[:,j].copy()
 V=D[i,:].copy()/q;S=(E[i,:].copy()-V*p)/q
 G.append((V,S));UG.append((U,W));D-=np.outer(U,V);E-=np.outer(W,V)+np.outer(U,S)
 print('shared q rank',r,'pivot mode,i,j',i//2401,i%2401,j,'normalized residual',float(np.max(np.abs(D/C))),float(np.max(np.abs(E/C))))
 if r==6: break
def bmat(h,L):
 g=[np.array([[F(1)]])]
 for n in range(24):
  T=np.zeros((n+2,n+2),dtype=np.longdouble)
  for i,j,k in ((0,0,(h-2)**2),(1,0,4*h-4),(0,1,4*h-4),(1,1,8)):T[i:i+n+1,j:j+n+1]+=k*g[-1]
  g.append(T)
 cap=24-L
 C=np.zeros((cap+1,cap+1),dtype=np.longdouble);K=C.copy()
 for n in range(L,25):
  p=Q(1)
  for j in range(1,L+1):p*=Q(j,2*j+1)
  for d in range((n-L)//2+1):
   m=L+2*d; q=n-m;T=np.zeros((cap+1,q+1),dtype=np.longdouble)
   for i in range(q+1):
    for a in range(i+d,cap-d+1):T[a,i]=rat(bc(cap-i-2*d,a-i-d),bc(cap,a))
   z=F(p.numerator)/F(p.denominator)*rat(bc(n,m)*2**L*64**d,4**n*fac(n)*fac(n+1))
   w=z*(T@g[q]@T.T);C+=w;K+=2*n*w
   p*=Q((m+1)*(m+2),(m+2-L)*(m+L+3))
 return C,K

# Actual q90 has W=exp(3ku) F7(u) and separate genuine h2/h6
# monopoles to old q1 and detached leaf. Keep common q exactly.
A,Ak=bmat(2,0);B,Bk=bmat(6,0)
X=np.zeros(25,dtype=np.longdouble);Xk=X.copy()
for n in range(25):
 for j in range(n+1):
  y=rat(bc(n,j)*36**(n-j)*28**j,4**n*fac(n)*fac(n+1))
  X[j]+=y;Xk[j]+=2*n*y
exp=np.array([rat(6**n,fac(n)) for n in range(49)],dtype=np.longdouble)
W=np.convolve(X,exp);Wk=np.convolve(Xk,exp)+np.convolve(X,np.arange(49)*exp)
# Two degree-24 native branch polynomials times degree-96 G products; then W72.
# shape L_mq indexes common q90 moments of two products.
MM=np.zeros((97,49),dtype=np.longdouble);MK=MM.copy()
for i,j in product(range(97),range(49)):
 D=np.array([beta(i+j+h,144-i-j) for h in range(73)],dtype=np.longdouble)
 v=CA[i]*CB[j];MM[i,j]=v*(W@D);MK[i,j]=v*(Wk@D)
Cv=np.array([F(bc(24,i)) for i in range(25)],dtype=np.longdouble)
AB=np.zeros((49,625),dtype=np.longdouble);ABk=AB.copy()
for i,j in product(range(25),range(25)):
 a=A[:,i]*Cv;b=B[:,j]*Cv;u=Ak[:,i]*Cv;v=Bk[:,j]*Cv
 AB[:,i*25+j]=np.convolve(a,b)/CB
 ABk[:,i*25+j]=(np.convolve(u,b)+np.convolve(a,v))/CB
Z=MM@AB;Zk=MK@AB+MM@ABk-3*Z
GG=[];GGk=[]
for i,j in product(range(6),range(6)):
 a,b=G[i];c,d=G[j]
 GG.append(np.convolve(a*CB,c*CB)/CA)
 GGk.append((np.convolve(b*CB,c*CB)+np.convolve(a*CB,d*CB))/CA)
G0=np.stack(GG);G1=np.stack(GGk)
H=G0@Z;Hk=G1@Z+G0@Zk
print('Native actual terminal bank H_{rs}(v,d):',H.shape,'entry max magnitudes',float(np.max(np.abs(H))),float(np.max(np.abs(Hk))))
print('H_00 ranges incl center exp3',tuple(map(float,(min(H[0]),max(H[0]),min(Hk[0]),max(Hk[0])))))
v=np.array([rat(bc(24,i)*4**i,5**24) for i in range(25)],dtype=np.longdouble)
u=np.kron(v,v)
for i,j in [(0,0),(0,1),(1,1),(2,4),(5,5)]:
 n=i*6+j
 print('H native anchor',i,j,float(H[n]@u/np.exp(F(3))),float(Hk[n]@u/np.exp(F(3))))
# Independent old h6 pin identity at u=.6 for all reported l.
for l,(C,K) in enumerate(M):
 X,Y=bmat(6,l)
 u=np.array([rat(bc(24-l,i)*4**i,5**(24-l)) for i in range(25-l)],dtype=np.longdouble)
 x=np.array([rat(bc(48,i)*4**i,5**48) for i in range(49)],dtype=np.longdouble)
 t=np.kron(x,x)
 q=(t@C[:,-1])/np.exp(F(8));k=(t@K[:,-1])/np.exp(F(8))
 assert abs(q-u@X@u)/q<F('1e-14') and abs(k-u@Y@u)/k<F('1e-14')
 print('true q=e0 old h6, mode',l,'passes')

# Independent signed residual check of ACTUAL computed factor values.
# Positive coefficient construction is computed with <7000 longdouble
# operations per path; pad original lifts by 1e-12 (value) and 4e-11 (k).
C=np.vstack([v for v,k in M]);K=np.vstack([k for v,k in M]);A=np.zeros_like(C);A1=A.copy();V=A.copy();V1=A.copy()
for (u,w),(r,s) in zip(UG,G):
 W=np.outer(u,r);X=np.outer(w,r);Y=np.outer(u,s)
 A+=W;A1+=X+Y;V+=np.abs(W);V1+=np.abs(X)+np.abs(Y)
assert np.finfo(np.longdouble).nmant>=63
eps=F('1e-16') # safe >64 arithmetic ulps after coefficient centers
e0=np.max((np.abs(C-A)+eps*(C+V))/C)+F('1e-12')
e1=np.max((np.abs(K-A1)+eps*(np.abs(K)+V1))/C)+F('4e-11')
assert e0<F('9.584e-7') and e1<F('6.908e-6')
print('directed rank6 residual incl numerical safety',float(e0),float(e1))
