import sys
from pathlib import Path
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p))
from coupled_moments import basis,objs,mid,err
from fractions import Fraction as F
from itertools import product
def hop(p,a):return tuple((x+(j==a))%6 for j,x in enumerate(p))
e=((0,1,0,0),1);f0=((0,1,1,0),1)
touch=[0,0,0]
for p0,aa,bb in ((p0,aa,bb) for p0 in product(range(6),repeat=4) for aa in range(4) for bb in range(aa+1,4)):
    q0={(p0,aa),(hop(p0,aa),bb),(hop(p0,bb),aa),(p0,bb)}
    touch[0]+=e in q0;touch[1]+=f0 in q0;touch[2]+=e in q0 and f0 in q0
assert touch==[6,6,1]
print("actual native Wilson faces per link and shared",touch,flush=True)
f=(p/'one_link.py').read_text().split('import mpmath as mp')[0]
f=f.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))','ep=[ix((0,1,0,0)),ix((0,2,0,0)),ix((0,1,1,0)),ix((0,2,1,0))]')
f=f.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,48));E[ep]=np.eye(48).reshape(4,4,3,48)')
# Slightly lower dyadic rounding or loosen guard if certified total source residual warrants.
f=f.replace('res*10**20','res*10**20')
exec(compile(f,'<fixed-native-endpoints>','exec'))
from scipy.linalg import qr
from sympy import Matrix,Rational,I as j,eye,re
from math import isqrt
vals=[(F(0),F(1)),(F(3,5),F(4,5)),(F(4,5),F(3,5)),(F(1),F(0))]
angles=[(F(-1),F(0)),(F(-3,5),F(4,5)),(F(0),F(1)),(F(3,5),F(4,5)),(F(1),F(0))]
pool=[]
for a,ar in vals:
 for b,br in vals:
  for z,w in angles:
   q=[a,ar,F(0),F(0)];r=[b,br*z,br*w,F(0)]
   t=ar*br*z
   row=[a**i*b**l*t**h for i,l,h in basis]
   if row not in [o[2] for o in pool]:pool.append((q,r,row))
Qp,Rp,opiv=qr(np.array([u[2] for u in pool],dtype=float).T,pivoting=True,mode='economic')
nodes=[pool[i] for i in opiv[:19]]
A=Matrix([n[2] for n in nodes]);Ai=A.inv(method="DM")
def tod(v):return F(int(v.p),int(v.q))
Ti=[[tod(Ai[i,k]) for i in range(19)] for k in range(19)]
LL=[sum(abs(v) for v in r) for r in Ti]
assert sum(LL)<10**5
weights=[[sum(v*w for v,w in zip(r,mid[k:k+19])) for r in Ti] for k in (0,19,38,57,76,95)]
print('actual interpolation tilted receipt L1', [float(sum(map(abs,a))) for a in weights],flush=True)
qrow=apq[0]
srccoef=tuple((qrow[:,None,None,None]*v[ids[0]]).sum(0).reshape(12,54) for v in x)
epcoef=tuple(v[ep].reshape(48,54) for v in x)
def ratmat(arr,R,C,s):
 return Matrix([[(int(arr[0][i,k])+j*int(arr[1][i,k]))/Rational(s) for k in C] for i in R])
P=list(range(48));J=list(range(3,9));S=list(range(48,54))
K=ratmat(epcoef,P,P,dd);Gq=ratmat(epcoef,P,S,dd);Qg=ratmat(srccoef,J,P,9*dd);S0=ratmat(srccoef,J,S,9*dd)
def Crot(q):
 a,b,c,d=map(Rational,q)
 U=Matrix([[0,-d,c],[d,0,-b],[-c,b,0]])
 return 2*a*U+2*U*U
def su(g):
 return Matrix([[Rational(int(2*g[s,t].real),2)+j*Rational(int(2*g[s,t].imag),2) for t in range(4)] for s in range(4)])
Sp=su(plus[1]);Sm=su(minus[1])
def af(B):
  U,piv=B.columnspace(),B.rref()[1]
  if not U:return Matrix.zeros(B.rows,0),Matrix.zeros(0,B.cols)
  U=Matrix.hstack(*U)
  inds=list(U.T.rref()[1])
  return U,U.extract(inds,range(U.cols)).inv()*B.extract(inds,range(B.cols))
def kron(X,Y):
 return Matrix.vstack(*(Matrix.hstack(*(X[i,k]*Y for k in range(X.cols))) for i in range(X.rows)))
def calc(q,r):
 Uc=[];Vc=[];zi=Matrix.zeros(12,12)
 for n,h in enumerate((q,r)):
    Cq=Crot(h)
    for u,v,Spr,Cm in ((24*n,24*n+12,Sm,Cq),(24*n+12,24*n,Sp,Cq.T)):
       a,b=af(-kron(Spr,Cm))
       if not a.cols:continue
       ba=Matrix.zeros(48,a.cols);bb=Matrix.zeros(b.rows,48)
       ba[u:u+12,:]=a;bb[:,v:v+12]=b
       Uc.append(ba);Vc.append(bb)
 if not Uc:
    pf=F(1);A0=S0
 else:
    U=Matrix.hstack(*Uc);V=Matrix.vstack(*Vc)
    assert U.cols<=16
    B=eye(U.cols)+V*K*U
    d=re(B.det(method="domain-ge"))
    un,vn=int(d.p),int(d.q)
    assert un>0
    pf=F(isqrt(un*10**80//vn),10**40)
    A0=S0-Qg*U*(B.inv(method="DM")*(V*Gq))
 T=3-re(sum(A0[i,i] for i in range(6)))/2
 return pf,pf*tod(T)
Pnode=[];Tnode=[]
for pos,(a,b,_) in enumerate(nodes):
 x1,y1=calc(a,b)
 Pnode.append(x1);Tnode.append(y1)
 print('native node',pos,float(x1),float(y1/x1),flush=True)
g=F(1295,2592);G=1/g;ef=F(1,10**10);du=ef*G;inv=1+2*G
invhat=inv/(1-2*inv*du)
terr=3*G*ef*(1+2*invhat*(F(1456,1000)+du))
ld=16*(2*inv*du)/(1-2*inv*du)
rel=ld/(1-ld)
normP=max(Pnode)+F(1,10**6)
assert (max(Pnode)+F(1,10**40))/(1-rel)<normP
epf=normP*rel/(2-rel)+F(1,10**40)
etp=epf*(max(abs(y/x) for x,y in zip(Pnode,Tnode))+terr)+normP*terr
assert epf<F(3,10**8) and etp<F(1,10**7)
def iq(a,b,ep):
 m=sum(x*y for x,y in zip(a,b));s=sum(map(abs,b))*ep
 s+=sum(LL)*err*(1+max(map(abs,a)))
 return m-s,m+s
basew=weights[0]
conw=[x+y for x,y in zip(weights[1],weights[2])]
p0=iq(Pnode,basew,epf);p1=iq(Pnode,conw,epf)
t0=iq(Tnode,basew,etp);t1=iq(Tnode,conw,etp)
nm=(t0[0]*p1[0]-t1[1]*p0[1],t0[1]*p1[1]-t1[0]*p0[0])
cov=(min(x/y**2 for x in nm for y in p0),max(x/y**2 for x in nm for y in p0))
mt=(t0[0]/p0[1],t0[1]/p0[0])
print("actual connected mean:",*[float(q) for q in mt])
print("actual connected Cov(T,1-q·r):",*[float(q) for q in cov])

assert F(200305794,10**8)<mt[0]<mt[1]<F(200305825,10**8)
assert F(-44,10**7)<cov[0]<cov[1]<F(-38,10**7)
a2w=[a+2*b+c for a,b,c in zip(*weights[3:6])]
p2=iq(Pnode,a2w,epf)
assert 0<p1[0] and 0<p0[0]
vh=p2[1]/p0[0]-(p1[0]/p0[1])**2
assert 0<vh<F(4,1000)
low=(F(38,10**7)**2)/vh
assert low>F(79,10**10)
singlelo,singlehi=F(20031847876,10**10),F(20031854117,10**10)
shift=(mt[0]-singlehi,mt[1]-singlelo)
assert F(-128,10**6)<shift[0]<shift[1]<F(-126,10**6)
print("same-law connected Var(shared deficit) upper",float(vh),"; scalar variance lower",float(low))
print("mean shift from actual one-link frozen parent:",*[float(q) for q in shift])
