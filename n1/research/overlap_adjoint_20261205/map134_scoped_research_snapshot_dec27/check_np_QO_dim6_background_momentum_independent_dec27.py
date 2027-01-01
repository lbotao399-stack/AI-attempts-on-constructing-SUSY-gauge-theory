import sympy as s,itertools as it,functools
I=s.I;P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
E=s.eye(2);Z=s.zeros(2);J=s.Matrix([[0,1],[-1,0]])
def block(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
G=[block(Z,-I*m,I*m,Z)for m in P]+[block(Z,E,E,Z)]
C=block(-J,Z,Z,J);Ci=C.inv();R=C*G[3];ed=Ci[2:,2:].inv()
t=[(g*Ci)[:2,2:]for g in G]
V=s.Matrix(2,4,lambda a,mu:sum(ed[a,b]*t[mu][0,b]for b in range(2)))
planes=list(it.combinations(range(4),2));A=[(G[i]*G[j]*Ci)[0,0]for i,j in planes]

# Independent momentum-space Taylor of one background ordinary gauge line.
Ga=s.diag(1,1,-1,-1)
A0=A;A=s.zeros(4);AR=s.zeros(4);er=[1,1,1,-1]
for m,(i,j) in enumerate(planes):
 a=A0[m];A[i,j]=a;A[j,i]=-a;ar=s.conjugate(a)*er[i]*er[j];AR[i,j]=ar;AR[j,i]=-ar
VR=R[2:,:].T*V.conjugate()*s.diag(*er)
p=s.symbols('p1:5',real=True);pt=s.Matrix(1,4,p);f=pt*A;fr=pt*AR
SS={};TT={}
for l,mu,nu in it.product(range(4),repeat=3):
 SS[l,mu,nu]=(int(l==mu)*G[nu]-int(l==nu)*G[mu])*Ci
 TT[l,mu,nu]=-SS[l,mu,nu]/2+sum((s.LeviCivita(mu,nu,l,d)*Ga*G[d]*Ci for d in range(4)),s.zeros(4))/2
def add(*args):
 z={}
 for aa in args:
  for n,a in aa.items():z[n]=z.get(n,0)+a
 return z
def sc(a,b):return {n:b*x for n,x in a.items()} if b else {}
def H0(U,B,rho):return 2*I*p[rho]*(U*B.T)[0]
def H1(U,B,rho,sig):return I*int(rho==sig)*(U*B.T)[0]+2*I*(U[sig]*B[rho]-U[rho]*B[sig])
def jet(L,B):
 dL=[L.diff(x)for x in p];ddL=[[v.diff(x)for x in p]for v in dL]
 U={1:L}
 U1=[{1:dL[i],2:-2*p[i]*L}for i in range(4)]
 U2=[[{1:ddL[i][j],2:-2*(p[j]*dL[i]+p[i]*dL[j]+int(i==j)*L),3:8*p[i]*p[j]*L}for j in range(4)]for i in range(4)]
 def hh0(U,r):return {n+1:H0(v,B,r)for n,v in U.items()}
 def hh1(U,r,a):return {n+1:H1(v,B,r,a)for n,v in U.items()}
 def prop1(r,a):return add(hh0(U1[a],r),hh1(U,r,a),sc(hh0(U,r),-I*int(a==3)))
 def prop2(r,a,b):return add(hh0(U2[a][b],r),hh1(U1[a],r,b),hh1(U1[b],r,a),
   sc(add(hh0(U1[a],r),hh1(U,r,a)),-I*int(b==3)),
   sc(add(hh0(U1[b],r),hh1(U,r,b)),-I*int(a==3)),sc(hh0(U,r),-int(a==3)*int(b==3)))
 return prop1,prop2
def kernels(i,j):
 v=V[j-2,:];vr=VR[i,:];vp=(v*pt.T)[0];vrp=(vr*pt.T)[0]
 B=-vp*f;L=-vrp*fr;prop1,prop2=jet(L,B)
 def L0(r):return I*(vrp*AR[r,:]+vr[r]*fr)
 def L1(r,a):return I*(vr[a]*AR[r,:]-AR[a,r]*vr)
 def R1(r,a):return I*(v[a]*A[r,:]-A[a,r]*v)
 def end1(r,a):return {1:((L1(r,a)-I*int(a==3)*L0(r))*B.T-L*R1(r,a).T)[0]}
 def end2(r,a,b):return {1:((-I*int(a==3)*L1(r,b)-I*int(b==3)*L1(r,a)-int(a==3)*int(b==3)*L0(r))*B.T)[0]}
 pF={};pDF={};eF={};eDF={}
 for ro,a in it.product(range(4),repeat=2):
  f0=TT[3,a,ro][i,j]
  if f0:
   z=-I*f0/2;pF=add(pF,sc(prop1(ro,a),z));eF=add(eF,sc(end1(ro,a),z))
 for ro,a,b in it.product(range(4),repeat=3):
  ff=-SS[b,a,ro][i,j]
  if ff:
   z=-ff/3;pDF=add(pDF,sc(prop2(ro,a,b),z));eDF=add(eDF,sc(end2(ro,a,b),z))
 return pF,eF,pDF,eDF
out=[{}for _ in range(4)]
for i,j in it.product(range(2),range(2,4)):
 z=kernels(i,j);out=[add(x,y)for x,y in zip(out,z)]
x=s.symbols('x1:5',real=True);r2=sum(z*z for z in x)
fs={1:1/(4*r2),2:-s.log(r2)/16,3:r2*s.log(r2)/128,4:-r2*r2*s.log(r2)/3072}
@functools.lru_cache(None)
def ft(n,mons):
 z=fs[n]
 for xx,e in zip(x,mons):z=s.diff(z,xx,e)
 return s.simplify((-I)**sum(mons)*z.subs(dict(zip(x,[0,0,0,-1]))))
def evaluate(out):
 ans=0
 for n,poly in out.items():
  poly=s.Poly(s.expand(poly),*p)
  z=sum(c*ft(n,m)for m,c in poly.terms())
  print(' denom',n,'terms',len(poly.terms()),'val',z,flush=True);ans+=z
 return s.simplify(ans)
for name,z in zip(['F prop','F source','DF prop','DF source'],out):
 print(name,evaluate(z),flush=True)
