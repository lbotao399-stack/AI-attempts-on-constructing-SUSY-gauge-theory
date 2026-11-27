from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp,link,zero,REVERSE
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
            pars=tuple(F((x.a+x.b)/2) if hasattr(x,"a") else x for x in link(coord,j))
            if pars!=zero:ss.append((tuple(a%N for a in coord),j,pars))
def disp(x,d):
    return tuple((a+(k==d))%N for k,a in enumerate(x))
I=sorted({x for x,j,q in ss}|{disp(x,j) for x,j,q in ss})
time0=22 if REVERSE else 2
time1=20 if REVERSE else 4
B=sorted([(time0,18,17,18),(time0,18,18,18),(time1,17,18,18),(time1,17,19,18)])
# Actual added virtual spatial direction2 links from first endpoint of each time pair.
assert len(ss)==17 and len(I)>0 and len(B)==4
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
print("data",len(X),no(K),np.linalg.norm(Q,2),REVERSE)
print('single AI',max(bd([x],I) for x in X))
for kind,tt in (('c',[(12,F(1))]),('tau',[(11,F(1,2)),(13,F(1,2))]),('r',[(11,F(1,2)),(13,F(1,2))])):
  Lx=2*sum(w*sum((max(abs(v.a),abs(v.b)) if hasattr(v,"a") else abs(v)) for cl in arms[t].values() for mask,v in deck(cl,kind)) for t,w in tt)
  print(kind,'source factor',Lx)
def back(a,b):
 return mxy(a,b)-MM(MM(mxy(a,I),Q),MM(K,mxy(I,b)))
for tag,A,B0 in [('II',I,I),('IB',I,B),('BI',B,I),('IP',I,P0),('XI',X,I)]:
 v=back(A,B0)
 print(tag,len(A),len(B0), max(no(v[k:k+12]) for k in range(0,len(v),12)) if tag=='XI' else no(v), 'D',bd(A,B0))
print('AI max',max(bd([x],I) for x in X), 'II',bd(I,I))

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

eta=F(1,20155392)
@lru_cache(None)
def ekern(a,b):
 dd=[(x-y+18)%36-18 for x,y in zip(a,b)]
 z=kd((abs(dd[0]),*sorted(map(abs,dd[1:]))))
 return float(5*(F(1,10**9)+eta*F(1,10**7)+eta**2*18**3))+float(eta)*sum(map(abs,z))
@lru_cache(None)
def bmerr(x,y):
 return F(int(no(np.array([[ekern(a,b) for b in y] for a in x]))*10**13)+2,10**13)
def bme(x,y):return bmerr(tuple(x),tuple(y))
from math import isqrt
eta=F(1,20155392);eps=F(1,10**9)+eta/(1-18*eta)
assert no(M)<3 and no(K)<3 and no(MM(M,K)-np.eye(len(M)))<1e-11
ek=F(10)*5*22*eps*2+F(1,10**9)
eki0=bme(I,I)
ek=10*2*eki0+F(1,10**9)
def eexact(A,B,a,b):
 ea=bme(A,I);eb=bme(I,B)
 return bme(A,B)+2*(ea*3*(b+eb)+a*(ek*(b+eb)+3*eb))+F(1,10**10)
assert bd(I,I)<.66 and max(bd([x],I) for x in X)<.66 and max(bd(I,B),bd(B,I))<.000130 and bd(I,P0)<.085
cert={}
for sym,A,B0,raw,a,b in [('II',I,I,F(630,1000),F(.66),F(.66)),('IB',I,B,F(128,10**6),F(.66),F(130,10**6)),('BI',B,I,F(128,10**6),F(130,10**6),F(.66)),('IP',I,P0,F(85,1000),F(.66),F(.085)),('XI',X,I,F(630,1000),F(.66),F(.66)),('BB',B,B,F(309,1000),F(130,10**6),F(130,10**6)),('XB',X,B,F(30,10**6),F(.66),F(130,10**6)),('BP',B,P0,F(32 if REVERSE else 10,10**6),F(130,10**6),F(.085))]:
 v=back(A,B0); cut=sym in ('XI','XB')
 val=max(no(v[k:k+12]) for k in range(0,len(v),12)) if cut else no(v)
 assert val<raw,(sym,val,raw)
 cert[sym]=raw+(max(eexact([x],B0,a,b) for x in A) if cut else eexact(A,B0,a,b))
# Adj Cartan rotation chord variation is ≤4 |u−u0| times, all changed hops direction1.
tau=F(1,50)/(1-F(1,50)*cert['II'])
gBB=cert['BB']+tau*cert['BI']*cert['IB']
gXB=cert['XB']+tau*cert['XI']*cert['IB']
gBP=cert['BP']+tau*cert['BI']*cert['IP']
delta=2*gXB*gBP/(1-2*gBB)
assert delta<F(78 if REVERSE else 27,10**10)
print('all-u all-m full-Haar propagator cap',float(delta), 'G blocks',*[float(x) for x in (gBB,gXB,gBP)])
nearest=no(block(B[0],B[1]))
assert nearest+float(5*eps)<.15
boot=2*F(3)*(F(130,10**6)+5*(isqrt(22*4-1)+1)*eps)**2 + tau*cert['BI']*cert['IB']
assert boot < F(12,10**8)
assert (8*F(15,100)+32*F(31,100)**2/(4*(1-2*F(31,100))))<4
assert 24*boot < F(5,10**6)
ref=F(102,100)*gXB*gBP
assert ref<(F(148,10**11) if REVERSE else F(53,10**11))
print('physical density-refined expected neutral Green cap',float(ref), 'background locality',float(boot))

loc=[(6,14,18,18),(16,18,14,18),(28,18,18,14),(32,18,18,18),(18,18,18,18),(8,18,18,18),(6,18,12,20),(8,12,20,14),(16,14,20,22),(18,22,20,14),(28,14,24,24),(30,24,14,18),(32,20,24,12),(18,18,12,24),(18,24,18,20),(30,18,22,20),(28,20,14,22),(16,22,18,20),(6,16,24,22),(8,22,20,24),(28,12,16,18),(32,24,16,20),(6,20,20,20),(8,24,24,18),(16,16,24,20),(30,12,20,18),(6,12,22,18),(16,24,22,14),(28,24,20,18),(32,12,24,20),(6,22,16,24),(16,24,18,18),(28,16,24,20),(32,18,16,24)]
if environ.get("ONLY24")=="yes":loc=loc[:22]
ts=[(28,17,17,17),(6,19,23,17),(16,15,21,19),(30,21,15,21),(8,17,17,17),(18,17,17,17)]
if REVERSE:
 loc=[((24-t)%36,x,y,z) for t,x,y,z in loc]
 ts=[((24-t-1)%36,x,y,z) for t,x,y,z in ts]
dirs=[2]*len(loc)+[0]*len(ts)
YY=[[v,disp(v,d)] for v,d in zip(loc+ts,dirs)]
def out(tag,L,R):
 W=back(L,R); cut=tag=='XY'
 print(tag, max(no(W[q:q+12]) for q in range(0,len(W),12)) if cut else no(W),"free",max(bd([k],R) for k in L) if cut else bd(L,R))
for i,Y in enumerate(YY):
 print('link',i)
 for tag,A,R in [('YY',Y,Y),('YB',Y,B),('BY',B,Y),('Y0',Y,P0),('XY',X,Y),('IY',I,Y),('YI',Y,I)]:
  out(tag,A,R)
 for j,Z in enumerate(YY):
  if j>i:out('cross'+str(j),Y,Z)
aI=F(66,100);aB=F(130,10**6);aP=F(85,1000)
g=[]
coh=[np.zeros((12,12),complex) for _ in X]; coher=F(0)
def bound(A,C,n,m,a,b,cut=False):
 W=back(A,C)
 val=max(no(W[k:k+12]) for k in range(0,len(W),12)) if cut else no(W)
 return F(int(val*10**9)+2,10**9)+(max(eexact([x],C,a,b) for x in A) if cut else eexact(A,C,a,b))
for i,Y in enumerate(YY):
 ai=F(int(max(bd(I,Y),bd(Y,I))*10**6)+2,10**6)
 assert max(bd(I,Y),bd(Y,I))<ai
 db=F(int(max(bd(B,Y),bd(Y,B))*10**6)+2,10**6)
 assert max(bd(B,Y),bd(Y,B))<db
 yi=bound(Y,I,2,22,ai,aI); iy=bound(I,Y,22,2,aI,ai)
 yy=bound(Y,Y,2,2,ai,ai)+tau*yi*iy
 yb=bound(Y,B,2,4,ai,aB)+tau*yi*cert['IB']
 by=bound(B,Y,4,2,aB,ai)+tau*cert['BI']*iy
 y0=bound(Y,P0,2,1,ai,aP)+tau*yi*cert['IP']
 xy=bound(X,Y,1,2,aI,ai,True)+tau*cert['XI']*iy
 g.append((yy,yb,by,y0,xy,yi,iy,ai))
 Jy=np.zeros((24,24),complex)
 Jy[:12,12:]=np.kron((I4-gm[dirs[i]])/2,np.diag([0,0,1]))
 Jy[12:,:12]=np.kron((I4+gm[dirs[i]])/2,np.diag([0,0,1]))
 FX=back(X,Y); FY=back(Y,P0)
 cx=max(no(FX[k:k+12]) for k in range(0,len(FX),12))
 cy=no(FY)
 dx=max(eexact([x],Y,aI,ai) for x in X)+tau*cert['XI']*iy
 dy=eexact(Y,P0,ai,aP)+tau*yi*cert['IP']
 coher+=dx*y0 + F(int(cx*10**11)+2,10**11)*dy
 for k in range(len(X)): coh[k] += MM(MM(FX[k*12:(k+1)*12],Jy),FY)

kb=2/(1-2*gBB)
mx=F(0);tx=[];xs=[];ys=[]; edge={}; Cc=F(207,100)
ch=0
for i,Y in enumerate(YY):
 yy,yb,by,y0,xy,yi,iy,ai=g[i]
 dk=kb*yb*by
 local=6*(ai+5*(isqrt(22*2-1)+1)*eps)**2+tau*yi*iy+dk
 print("local",i,float(yy+dk),float(local)); assert yy+dk<F(30,100) and local<F(125,10**6)
 ch+=4*Cc*dk
 xs.append(xy+kb*gXB*by);ys.append(y0+kb*yb*gBP)
 for j,Z in enumerate(YY):
  if i==j:continue
  _,zb,bz,_,_,zi,iz,aj=g[j]
  tmp=bound(Y,Z,2,2,ai,aj)+tau*yi*iz+kb*yb*bz
  mx=max(mx,tmp)
  tx.append(tmp)
  edge[i,j]=Cc*tmp
row=max(max(sum(edge[i,j] for j in range(len(YY)) if i!=j),sum(edge[j,i] for j in range(len(YY)) if i!=j)) for i in range(len(YY)))
print('collective prebounds',float(mx),float(row),float(ch));assert row<F(1,3)
# E C offdiag 4 by 4 block, C max 5. For M=E C, ||M||_2≤row,
# ||M||_F²≤24·25 sum offdiag block operator bounds squared; linear trace exactly zero.
xc=F(8)*Cc**2*sum(v*v for v in tx)/(4*(1-row))
print("Pf cross",float(xc)); assert xc<F(25,1000) and ch<F(1,50)
# Aggregate physical Pf vs product of isolated conditioned single-link ratios e^±xc.
# Each diagonal relative Pf has |log|≤4v+12·.000105; radial constant <1.01 already incl 1e-5; extend.
factor=F(49,100)
# ||offdiag contribution|| ≤ 5 max_y * sum(x)·row/(1−row).
collective=factor*sum(x*y for x,y in zip(xs,ys))+5*max(ys)*sum(xs)*row/(1-row)
# Normalize the genuine B-marginal: all isolated links' determinant logs change ≤ch,
# offdiag log compared to no old B is ≤2·xc, then another factor of two under normalization.
shift=2*(ch+2*xc)


base=sum(x*y for _,_,_,y,x,*_ in g)
mixed=sum(x*y-g[i][3]*g[i][4] for i,(x,y) in enumerate(zip(xs,ys)))
rho=F(78,1000)
cohm=F(int(max(no(z) for z in coh)*10**14)+2,10**14)+F(1,10**12)
diagneutral=rho*(cohm+coher)+F(65,10000)*base
print("coherent diagonal",float(cohm),float(coher),float(base),float(diagneutral))

mixedtails=factor*mixed
first=sum((F(16,100)*g[i][4]*g[j][3]+Cc**2*(xs[i]*ys[j]-g[i][4]*g[j][3]))*edge[i,j]/Cc for i in range(len(YY)) for j in range(len(YY)) if i!=j)
long=sum(Cc*xs[i]*sum(edge[i,j]*(row*max(ys)/(1-row)) for j in range(len(YY)) if j!=i) for i in range(len(YY)))
off=first+long



dlowsq=F(0); maxrowsq=F(0)
for i in range(len(YY)):
 maxrowsq=max(maxrowsq, sum((edge[i,j]/Cc)**2 for j in range(len(YY)) if j!=i),sum((edge[j,i]/Cc)**2 for j in range(len(YY)) if j!=i))
 for j in range(len(YY)):
  if i==j:continue
  ddij=kb*g[i][1]*g[j][2]
  ddjj=kb*g[j][1]*g[j][2]
  dlowsq+=16*(Cc*ddij+(edge[i,j]/Cc)*Cc**2*ddjj)**2
def ru(x):
 from math import isqrt
 k=10**14
 return F(isqrt(x.numerator*k*k//x.denominator)+1,k)
lc=ru(8*Cc**2*sum(v*v for v in tx))*ru(dlowsq)/(2*(1-row))
eff=F(125,10**6)+Cc*maxrowsq/(1-row)
print('actual conditional all-other coupling and old defect', 'effective local',float(eff),'old cross specific',float(lc),'old log range',float(ch+lc))
dlt=diagneutral+mixedtails+off+(ch+lc)*delta

print('collective diagonal neutral',float(diagneutral),'mixing',float(mixedtails),'offdiagonal',float(off))

print('collective blocks',float(mx),float(row),'log offdiag',float(xc),'log diag tilt',float(ch),'normalized old shift exponent',float(shift))
print('collective promoted Green Green expectation',float(dlt),'and old combined',float(dlt+ref))
print('free nearest bound for new links', nearest)
assert all(no(block(y[0],y[1]))+float(5*eps)<.061 for y in YY)
assert 8*F(61,1000)+32*F(3,10)**2/(4*(1-2*F(3,10)))<F(5,2)
print('forward-nearest coeff',coeffs(YY[0][0],YY[0][1]),'backward',coeffs(YY[0][1],YY[0][0]))

hf=F.from_float(float(coeffs(YY[0][0],YY[0][1])[0]+coeffs(YY[0][0],YY[0][1])[3]))
he=bme(YY[0],YY[0])
assert F(-154,10000)<hf-he<hf+he<F(-152,10000)
assert xc<F(25,1000)
assert 4/F(939,1000)<(Cc-F(14,10000))**2


assert xc<F(25,1000)
assert (F(7917,10**5)+F(54,10**5)*F(61,1000))*F(106,100)<F(85,1000)
assert (F(46,100)+F(54,10**5)*F(61,1000))*F(106,100)<F(49,100)
# One-angle directional projection cap .46*sqrt(2/3)+correction <.378.
assert F(46,100)*F(817,1000)+F(14,10**4)<F(378,1000)
assert F(378,1000)**2*F(110,100)<F(16,100)
assert xc<F(25,1000)
assert F(776,10000)/F(106,100)-F(54,10**5)*F(61,1000)*F(106,100)>F(78,1000)-F(65,10000)
assert (F(7917,10**5)+F(54,10**5)*F(61,1000))*F(106,100)<F(78,1000)+F(65,10000)


for Y in YY[-len(ts):]:
 ht=coeffs(Y[0],Y[1]); et=bme(Y,Y); htval=F.from_float(float(ht[0]+ht[1]))
 print('temporal native h',Y[0],float(htval-et),float(htval+et))
 assert F(-154,10000)<htval-et<htval+et<F(-152,10000)
assert eff<F(11,10**4)
assert lc<F(4,10**4)
assert dlt<F(55,10**11)
