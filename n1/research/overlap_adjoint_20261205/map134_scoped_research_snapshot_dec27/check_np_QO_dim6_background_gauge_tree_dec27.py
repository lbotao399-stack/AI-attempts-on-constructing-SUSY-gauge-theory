import sympy as s,itertools as it,math
from sympy import QQ_I
I=s.I;P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
E=s.eye(2);Z=s.zeros(2);J=s.Matrix([[0,1],[-1,0]])
def block(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
G=[block(Z,-I*m,I*m,Z) for m in P]+[block(Z,E,E,Z)]
C=block(-J,Z,Z,J);Ci=C.inv();R=C*G[3];ed=Ci[2:,2:].inv();Ga=s.diag(1,1,-1,-1)
t=[(g*Ci)[:2,2:]for g in G]
V=s.Matrix(2,4,lambda a,mu:sum(ed[a,b]*t[mu][0,b]for b in range(2)))
er=[1,1,1,-1];VR=R[2:,:].T*V.conjugate()*s.diag(*er)
planes=list(it.combinations(range(4),2));A=s.zeros(4);AR=s.zeros(4)
for m,(i,j) in enumerate(planes):
 a=(G[i]*G[j]*Ci)[0,0];A[i,j]=a;A[j,i]=-a;ar=s.conjugate(a)*er[i]*er[j];AR[i,j]=ar;AR[j,i]=-ar
q=QQ_I.convert;zq=q(0);oq=q(1)
N=5;ZERO=(0,)*8
def const(c):
 c=q(c);return {} if not c else {ZERO:c}
def add(*vs):
 o={}
 for v in vs:
  for k,c in v.items():o[k]=o.get(k,zq)+c
 return {k:c for k,c in o.items()if c}
def sc(v,c):
 c=q(c);return {} if not c else {k:x*c for k,x in v.items()}
def mul(a,b):
 o={}
 for k,c in a.items():
  dk=sum(k)
  for l,d in b.items():
   if dk+sum(l)>N:continue
   m=tuple(x+y for x,y in zip(k,l));o[m]=o.get(m,zq)+c*d
 return {k:c for k,c in o.items()if c}
def der(v,a):
 o={}
 for k,c in v.items():
  if k[a]:m=list(k);m[a]-=1;o[tuple(m)]=c*k[a]
 return o
def ev(v,inds=()):
 e=[0]*8
 for i in inds:e[i]+=1
 return v.get(tuple(e),zq)*math.prod(math.factorial(n)for n in e)
def variable(a,c=0):
 k=[0]*8;k[a]=1
 return add(const(c),{tuple(k):oq})
x=[variable(i,-1 if i==3 else 0)for i in range(4)]
y=[variable(i+4,0)for i in range(4)]
r=[add(x[i],sc(y[i],-1))for i in range(4)];m=[sc(add(x[i],y[i]),s.Rational(1,2))for i in range(4)]
r2=add(*[mul(v,v)for v in r]);u=add(r2,const(-1))
powU=const(1);h={};g0=const(s.Rational(1,4))
for n in range(1,N+1):
 powU=mul(powU,u);h=add(h,sc(powU,s.Rational((-1)**n,16*n)));g0=add(g0,sc(powU,s.Rational((-1)**n,4)))
# h=-log r²/16, g0=1/(4r²), both strip pi²
JJ=[[sc(mul(add(sc(r2,int(i==j)),sc(mul(r[i],r[j]),-1)),h),s.Rational(-1,12))for j in range(4)]for i in range(4)]
# vacuum tensors with A_VEV=1: S=delta gamma Ci, T=-S/2+epsilon Gamma gamma Ci/2
SS={};TT={}
for l,mu,nu in it.product(range(4),repeat=3):
 SS[l,mu,nu]=(int(l==mu)*G[nu]-int(l==nu)*G[mu])*Ci
 TT[l,mu,nu]=-SS[l,mu,nu]/2+sum((s.LeviCivita(mu,nu,l,d)*Ga*G[d]*Ci for d in range(4)),s.zeros(4))/2
# gauge derivative source coefficient lists after spin index fixed
def lsrc(i):
 return [(l,mu,nu,q(VR[i,l]*AR[mu,nu])) for l,mu,nu in it.product(range(4),repeat=3)if VR[i,l]*AR[mu,nu]!=0]
def rsrc(j):
 return [(k,ro,si,q(V[j-2,k]*A[ro,si]))for k,ro,si in it.product(range(4),repeat=3)if V[j-2,k]*A[ro,si]!=0]
# free point check: each g0 derivative times S(x)=(G4 Ci)/(2 pi²) per color
free=zq
for i,j in it.product(range(2),range(2,4)):
 for l,mu,nu,lc in lsrc(i):
  for k,ro,si,rc in rsrc(j):
   if nu==si:free+=lc*rc*ev(g0,(l,mu,k+4,ro+4))*q((G[3]*Ci)[i,j]/2)*3
print('free Dcan coefficient',free,flush=True);assert free==q(360)
def kernel(i,j,mode):
 # Substitute ad color contraction AFTER endpoint derivatives: ad F color=-f(background,left,right).
 # spin Taylor x4=-1 => +T[4] for F, -S for DF.
 F=[[q(TT[3,mu,nu][i,j]) if mode=='F' else zq for nu in range(4)]for mu in range(4)]
 DF=[[[q(-SS[l,mu,nu][i,j]) if mode=='DF' else zq for nu in range(4)]for mu in range(4)]for l in range(4)]
 IA=[]
 for ro in range(4):
  IA.append(add(*[sc(mul(m[a],h),F[a][ro]/2)for a in range(4)],*[sc(add(mul(mul(m[a],m[b]),h),JJ[a][b]),DF[b][a][ro]/3)for a,b in it.product(range(4),repeat=2)]))
 div=add(*[sc(mul(m[a],h),DF[ro][a][ro]/3)for a,ro in it.product(range(4),repeat=2)])
 orbital=add(div,*[sc(der(IA[ro],ro+4),-2)for ro in range(4)])
 G1=[[add(sc(orbital,int(nu==si)),sc(h,2*F[nu][si]),*[sc(mul(m[a],h),2*DF[a][nu][si])for a in range(4)])for si in range(4)]for nu in range(4)]
 def Afield(z,ro):
  return add(*[sc(z[a],F[a][ro]/2)for a in range(4)],*[sc(mul(z[a],z[b]),DF[b][a][ro]/3)for a,b in it.product(range(4),repeat=2)])
 ax=[Afield(x,ro)for ro in range(4)];ay=[Afield(y,ro)for ro in range(4)]
 out=zq;orb=zq;spin=zq;conn=zq
 for l,mu,nu,lc in lsrc(i):
  for k,ro,si,rc in rsrc(j):
   co=lc*rc;inds=(l,mu,k+4,ro+4)
   val=ev(G1[nu][si],inds)
   o=ev(orbital,inds) if nu==si else zq
   cc=zq
   if nu==si:
    cc+=ev(ax[l])*ev(g0,(mu,k+4,ro+4))+ev(ax[mu])*ev(g0,(l,k+4,ro+4))+ev(ax[mu],(l,))*ev(g0,(k+4,ro+4))
    cc-=ev(ay[k])*ev(g0,(l,mu,ro+4))+ev(ay[ro])*ev(g0,(l,mu,k+4))+ev(ay[ro],(k+4,))*ev(g0,(l,mu))
   orb+=co*o;spin+=co*(val-o);conn+=co*cc;out+=co*(val+cc)
 # Full variation of D_lambda F includes +g[a_lambda,F_bg] at each root.
 extra=zq
 for l in range(4):
  lc0=q(VR[i,l])*sum((q(AR[mu,nu])*(F[mu][nu]-DF[3][mu][nu]) for mu,nu in planes),zq)
  if lc0:
   for k,ro,si,rc in rsrc(j):
    if si==l:extra-=lc0*rc*ev(g0,(k+4,ro+4))
 for k in range(4):
  rc0=q(V[j-2,k])*sum((q(A[mu,nu])*F[mu][nu] for mu,nu in planes),zq)
  if rc0:
   for l,mu,nu,lc in lsrc(i):
    if nu==k:extra+=lc*rc0*ev(g0,(l,mu))
 return out+extra,orb,spin,conn,extra
for mode in ['F','DF']:
 z=[zq]*5
 for i,j in it.product(range(2),range(2,4)):
  v=kernel(i,j,mode);z=[a+b for a,b in zip(z,v)]
 print(mode,'total,orbital,spin,connection,source',z,flush=True)
# multiply total by g*A_VEV/pi². A_VEV=gJ²/24=-g X6/12.
