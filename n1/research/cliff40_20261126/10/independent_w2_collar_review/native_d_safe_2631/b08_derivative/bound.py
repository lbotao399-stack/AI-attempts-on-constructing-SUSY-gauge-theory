from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp,link,zero,REVERSE,wilson_price
from math import sqrt
from os import environ
from scipy.linalg import lu_factor,lu_solve
import numpy as np
# Machin bounds, exact alternating arctan remainders.
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
old0,old1=pi0,pi1
T=10**30
pi0,pi1=F(int(old0*T),T),F(int(old1*T)+1,T)
assert pi0<old0<old1<pi1
@lru_cache(None)
def trig(a,odd):
    a=(F(a)+1)%2-1
    x=a*pi0
    n=40
    s=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(n))
    e=abs(x)**(2*n+odd)/factorial(2*n+odd)+abs(a)*(pi1-pi0)
    # Degree <=79 cosine/sine truncated Taylor point; alternating decreasing tail.
    y=float(s)
    assert abs(F.from_float(y)-s)+e<F(1,10**15)
    return y
N=36
axes=[list(F(2*j+1,N) for j in range(N//2))]+[list(F(2*j,N) for j in range(1+N//2))]*3
wt=[[2]*(N//2)]+[[1]+[2]*(N//2-1)+[1]]*3
def grids(fn):
    return np.meshgrid(*(np.array([fn(x,i) for x in a]) for i,a in enumerate(axes)),indexing="ij",sparse=True)
cs=grids(lambda p,i:trig(p,0)); sn=grids(lambda p,i:trig(p,1))
wg=np.meshgrid(*(np.array(w,dtype=np.int64) for w in wt),indexing="ij",sparse=True)
weight=wg[0]*wg[1]*wg[2]*wg[3]
assert weight.sum()==N**4
mass=F(environ.get("B08_M","0"))
assert abs(mass)<=F(1,20155392)
D=(4+float(mass))-cs[0]-cs[1]-cs[2]-cs[3]
d=D*D+sn[0]**2+sn[1]**2+sn[2]**2+sn[3]**2

def psum(z):
    v=np.ravel(z)
    while len(v)>1:
        if len(v)%2:v=np.concatenate([v,[0.]])
        v=v[::2]+v[1::2]
    return v[0]
@lru_cache(None)
def kernel(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[psum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if i!=j:z=z*c[j]
        cc.append(psum(z/d)/N**4)
    return cc
lo=d-5e-13
assert np.min(lo)>1/325 and psum(weight/(lo*lo))/N**4<.9
I4=np.eye(4);I12=np.eye(12);I3=np.eye(3)
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
gm=[np.diag([1,1,-1,-1])]+[np.block([[np.zeros((2,2)),1j*p],[-1j*p,np.zeros((2,2))]]) for p in P]
gs=[I4]+gm
def ad(q):
    w,z=map(float,q);x=y=0.0
    v=np.array([x,y,z]); K=np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
    return (2*w*w-1)*I3+2*np.outer(v,v)+2*w*K
@lru_cache(None)
def coeffs(x,y):
    dd=[a-b for a,b in zip(x,y)]
    dt=(dd[0]+18)%36-18
    ph=(-1)**(((dd[0]-dt)//36)%2)
    sp=[(k+18)%36-18 for k in dd[1:]]
    jj=sorted(range(3),key=lambda k:abs(sp[k]))
    raw=kernel((abs(dt),*(abs(sp[k]) for k in jj)))
    out=[raw[0],raw[1]*(1 if dt>=0 else -1),0,0,0]
    for i,j in enumerate(jj):out[2+j]=raw[2+i]*(1 if sp[j]>=0 else -1)
    return tuple(ph*x for x in out)
@lru_cache(None)
def block(x,y):return np.kron(sum(x*g for x,g in zip(coeffs(x,y),gs)),I3)
ss=[]
for t in (11,12,13,24,35):
    for x in range(-3,4):
        for j in (0,1):
            coord=(t,x,0,0)
            pars=link(coord,j)
            if pars!=zero:ss.append((tuple(a%N for a in coord),j,pars))
def disp(x,d):
    return tuple((a+(k==d))%N for k,a in enumerate(x))
I=sorted({x for x,j,q in ss}|{disp(x,j) for x,j,q in ss})
time0=22 if REVERSE else 2
time1=20 if REVERSE else 4
B=sorted([(time0,18,17,18),(time0,18,18,18),(time1,17,18,18),(time1,17,19,18)])
# Actual added virtual spatial direction2 links from first endpoint of each time pair.
assert len(ss)==12 and len(I)==16 and len(B)==4
P0=[(0,0,0,0)]
X=sorted({(t,)+src for t in (11,12,13) for src in arms[t]})
Q=np.zeros((12*len(I),12*len(I)),complex)
for x,j,r in ss:
    a=12*I.index(x);b=12*I.index(disp(x,j))
    z=ad(r)-I3
    sg= -1 if j==0 and x[0]==35 else 1
    Q[a:a+12,b:b+12]+=-sg*np.kron((I4-gm[j])/2,z)
    Q[b:b+12,a:a+12]+=-sg*np.kron((I4+gm[j])/2,z.T)
def mxy(x,y):return np.block([[block(i,j) for j in y] for i in x])
def no(M):return max(np.linalg.norm(M,1),np.linalg.norm(M,np.inf))
def bd(x,y):
    P=np.asarray([[sum(abs(z) for z in coeffs(i,j)) for j in y] for i in x])
    return no(P)
MM=lambda a,b:np.einsum('ij,jk->ik',a,b)
M=np.eye(12*len(I))+MM(mxy(I,I),Q)
K=np.linalg.inv(M)
assert no(MM(M,K)-np.eye(len(M)))<1e-11
print("matrix bounds",no(Q),no(M),no(K)); assert no(Q)<10 and no(M)<10 and no(K)<10
# Compute verified enclosure inputs for baseline M and cross terms.
sc={}
for label,xa,xb in [('BB',B,B),('BP',B,P0),('XB',X,B)]:
    v=mxy(xa,xb)-MM(MM(mxy(xa,I),Q),MM(K,mxy(I,xb)))
    if label=='XB':
        nbr=max(no(v[k:k+12]) for k in range(0,len(v),12))
    else:nbr=no(v)
    sc[label]=nbr
    print(label,nbr,'direct',bd(xa,xb),'AI',bd(xa,I),'IB',bd(I,xb))
print("data",len(X),no(K),np.linalg.norm(Q,2),wilson_price(),REVERSE)
print('single AI',max(bd([x],I) for x in X))
for kind,tt in (('c',[(12,F(1))]),('tau',[(11,F(1,2)),(13,F(1,2))]),('r',[(11,F(1,2)),(13,F(1,2))])):
  Lx=2*sum(w*sum(abs(v) for cl in arms[t].values() for mask,v in deck(cl,kind)) for t,w in tt)
  print(kind,'source factor',Lx)
from math import factorial,isqrt
eta=F(1,12*N**4)
eps=F(1,10**9)+eta/(1-18*eta)
Ek=3*(3*(160*eps+F(1,10**10))+F(1,10**9))
def erra(n,m,cA,cB):
    # A->I and I->B use spectral norm by weighted block rows / column.
    eA=5*isqrt(16*n)*eps;eB=5*isqrt(16*m)*eps
    return 5*isqrt(n*m)*eps+2*(eA*3*(cB+eB)+cA*(Ek*(cB+eB)+3*eB))+F(1,10**10)
assert no(MM(M,K)-np.eye(len(M)))<1e-11 and no(M)<3 and no(K)<F(27,10)
assert sc["BB"]<F(309,1000) and sc["XB"]<F(29,10**6)
assert max(bd([x],I) for x in X)<F(53,100)
assert max(bd(I,B),bd(B,I))<F(95,10**6)
assert bd(I,P0)<F(85,1000)
assert sc["BP"]<F(32 if REVERSE else 10,10**6)
# Keep much wider constants than observed rounding margins for the native proof.
gbb=F(309,1000)+erra(4,4,F(95,10**6),F(95,10**6))
gxb=F(29,10**6)+erra(1,4,F(53,100),F(95,10**6))
gbp=F(32 if REVERSE else 10,10**6)+erra(4,1,F(95,10**6),F(85,1000))
assert gbb<F(32,100)
Gchange=2*gxb*gbp/(1-2*gbb)
print('certified BB/XB/BP',*[float(v) for v in (gbb,gxb,gbp)], 'source delta G',float(Gchange))
def outward(m,e):return m-e,m+e
def mix(a,b,s=1):return tuple([a[0]+(b[0] if s==1 else -b[1]),a[1]+(b[1] if s==1 else -b[0])])
def scale(a,c):return tuple(sorted([c*t for t in a]))
def productbox(a,b):
    z=[u*v for u in a for v in b];return min(z),max(z)
def evalslot(d,kind,proj):
    total=F(0);l1=F(0); src=deck(source,'c')
    for dx,cl in arms[d].items():
        cf=kernel((d,*dx))
        for a,u in deck(cl,kind):
            for b,w in zip((0,1,2,4,8),cf):
                for c,v in src:
                    z,k=gp((proj,a,b,c))
                    if not z:
                        total-=4*k*u*v*F.from_float(float(w));l1+=abs(4*u*v)
    L=2*sum(sum(abs(u) for _,u in deck(cl,kind)) for cl in arms[d].values())
    return outward(total,l1*eps+L*Gchange)
tau=[];R=[];Cs=[]
for i in (0,1):
    Cs.append(evalslot(12,'c',i))
    tau.append(scale(mix(evalslot(13,'tau',i),evalslot(11,'tau',i),-1),F(1,2)))
    R.append(scale(mix(evalslot(13,'r',i),evalslot(11,'r',i),-1),F(1,2)))
Pphys=mix(productbox(tau[0],R[1]),productbox(tau[1],R[0]),-1)
Dphys=mix(productbox(Cs[0],tau[1]),productbox(Cs[1],tau[0]),-1)
if REVERSE:assert Pphys[1]<-F(1,10**10)
else:assert Pphys[0]>F(4,10**11)
print('all-m actual two-link conditioned P,D',tuple(map(float,Pphys)),tuple(map(float,Dphys)))
Qsave=Q.copy()

# Reconstruct genuine original undifferenced Q^(M±E)_gamma0 sectors.
for t in (11,13):
    b=[[evalslot(t,k,i) for i in (0,1)] for k in ('tau','r')]
    # tau and r are gamma0 rotated, so ell1/ell2 swap for unrotated E/M.
    Q=[]
    for j in (1,-1):
        g=[mix(y,x,j) for x,y in zip(b[1],b[0])]
        # both slots same M±E; point-source M absent -> probe sign j.
        Q.append([scale(mix(g[0],g[1],s),F(-j,2)) for s in (1,-1)])
    print('unnormalized operator order fixed; conditional Q arm',t,[[tuple(map(float,t)) for t in row] for row in Q])
z=F(48)
ilo=sum(F(24**(2*k+1),factorial(k)*factorial(k+1)) for k in range(150))
iup=ilo+F(24**301,factorial(150)*factorial(151))/(1-F(24**2,151*152))
elo=sum(z**k/factorial(k) for k in range(200))
eup=elo+z**200/factorial(200)/(1-z/201)
hl=2*ilo/(z*eup); hu=2*iup/(z*elo)
assert F(23,10000)<hl<hu<F(25,10000)
ql=hl**2*F(36,100)**12
qu=hu**2*F(164,100)**12
print('strict matched-physical two-link Z/(baseline Wilson*Pf)',float(ql),float(qu))
import json
def jpair(a):
 return [str(v) for v in a]
center=lambda a:sum(a)/2
rad=lambda a:(a[1]-a[0])/2
print('DATA '+json.dumps(dict(boxes=[jpair(a) for a in Cs+tau+R], cores=[str(center(a)) for a in Cs+tau+R], dG=str(Gchange))))
from collections import defaultdict
def mapcoeff(d,kind,proj):
 out=defaultdict(F)
 for xyz,cl in arms[d].items():
  for a,u in deck(cl,kind):
   for i,b in enumerate((0,1,2,4,8)):
    for c,v in deck(source,'c'):
     z,k=gp((proj,a,b,c))
     if not z:out[(d,xyz,i)]-=4*k*u*v
 return out
def coeff(kind,proj,stencil):
 q=defaultdict(F)
 for d,w in stencil:
  for key,val in mapcoeff(d,kind,proj).items():q[key]+=w*val
 return list((list(k),str(v)) for k,v in sorted(q.items()) if v)
print('COEF '+json.dumps([coeff('tau',i,((13,F(1,2)),(11,F(-1,2)))) for i in (0,1)]+[coeff('r',1,((13,F(1,2)),(11,F(-1,2))))]))
@lru_cache(None)

def kd(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[psum(weight*(d-2*D*D)*c[0]*c[1]*c[2]*c[3]/d**2)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if i!=j:z=z*c[j]
        cc.append(psum(-2*D*z/d**2)/N**4)
    return cc
@lru_cache(None)
def bkd(x,y):
    dd=[a-b for a,b in zip(x,y)]
    dt=(dd[0]+18)%36-18
    ph=(-1)**(((dd[0]-dt)//36)%2)
    sp=[(k+18)%36-18 for k in dd[1:]]
    jj=sorted(range(3),key=lambda k:abs(sp[k]))
    raw=kd((abs(dt),*(abs(sp[k]) for k in jj)))
    out=[raw[0],raw[1]*(1 if dt>=0 else -1),0,0,0]
    for i,j in enumerate(jj):out[2+j]=raw[2+i]*(1 if sp[j]>=0 else -1)
    return np.kron(sum(ph*x*g for x,g in zip(out,gs)),I3)
def dxy(x,y):return np.block([[bkd(i,j) for j in y] for i in x])
Q=Qsave

Kp=-MM(MM(K,MM(dxy(I,I),Q)),K)
ds={}
for label,xa,xb in [('BB',B,B),('BP',B,P0),('XB',X,B)]:
    v=dxy(xa,xb)-MM(MM(dxy(xa,I),Q),MM(K,mxy(I,xb)))-MM(MM(mxy(xa,I),Q),MM(Kp,mxy(I,xb)))-MM(MM(mxy(xa,I),Q),MM(K,dxy(I,xb)))
    ds[label]=max(no(v[k:k+12]) for k in range(0,len(v),12)) if label=='XB' else no(v)
print('DERIV_NUM',ds,'Kp',no(Kp))
def e(n,m,ep):return 5*(isqrt(n*m-1)+1)*ep
eps0=F(1,10**9); eps1=F(1,10**7)
def mp(a,b):
 na,ea=a;nb,eb=b
 return na*nb,na*eb+ea*nb+ea*eb
def ms(*a):
 return sum(v[0] for v in a),sum(v[1] for v in a)
def prod(*a):
 from functools import reduce
 return reduce(mp,a)
def pack(x,y,o=0):
 M=(mxy if o==0 else dxy)(x,y)
 return F(int(float(no(M))*10**9)+1,10**9),e(len(x),len(y),eps0 if o==0 else eps1)
qp=(F(4),0)
ki=(F(27,10),3*(3*(F(4)*e(16,16,eps0)+F(1,10**10))+F(1,10**9)))
kpi=(F(int(float(no(Kp))*10**9)+1,10**9),prod(ki,pack(I,I,1),qp,ki)[1]+F(1,10**9))
def target(x,y):
 p=lambda a,b,o=0:pack(a,b,o)
 return ms(p(x,y,1),prod(p(x,I,1),qp,ki,p(I,y)),prod(p(x,I),qp,kpi,p(I,y)),prod(p(x,I),qp,ki,p(I,y,1)))[1]+F(1,10**9)
der={}
for label,x,y in [('BB',B,B),('BP',B,P0),('XB',X,B)]:
 err=max(target([u],y) for u in x) if label=='XB' else target(x,y)
 der[label]=F(int(ds[label]*10**9)+1,10**9)+err
print('CERT',{k:float(v) for k,v in der.items()})
assert der['BB']<F(79,1000) and der['XB']<F(400,10**6) and der['BP']<F(450 if not REVERSE else 220,10**6)
fac=1-2*gbb
delta1=2*(der['XB']*gbp +gxb*der['BP'])/fac+4*gxb*gbp*der['BB']/fac**2
# score for relative Pf normalization: rank at most 24 because two undirected chiral link updates, each rank ≤12.
score=24*der['BB']/fac
omega=delta1+2*Gchange*score
def coreprime(d,kind,i):
  out=F(0); an=F(0)
  for dx,cl in arms[d].items():
   for a,u in deck(cl,kind):
    for b,v in zip((0,1,2,4,8),kd((d,*dx))):
     for c,w in deck(source,'c'):
      z,k=gp((i,a,b,c))
      if not z:out-=4*k*u*w*F.from_float(float(v));an+=abs(4*u*w)
  return out,an*eps1
prim=[]
for kind in ('c','tau','r'):
 for i in (0,1):
    h=coreprime(12,kind,i) if kind=='c' else tuple((x-y if j==0 else x+y)/2 for j,(x,y) in enumerate(zip(coreprime(13,kind,i),coreprime(11,kind,i))))
    prim.append((h[0],h[1]+{'c':50,'tau':10,'r':20}[kind]*omega))
print('DER '+json.dumps({'cert':{k:str(v) for k,v in der.items()},'omega':str(omega),'score':str(score),'delta1':str(delta1),'prim':[jpair(h) for h in prim]}))
