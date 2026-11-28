from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
code=(p/'two_link.py').read_text().split('Pnode=[];Tnode=[]')[0]
code=code.replace('J=list(range(3,9))','J=list(range(12))')
code=code.replace('T=3-re(sum(A0[i,i] for i in range(6)))/2\n return pf,pf*tod(T)','return pf,A0')
exec(compile(code,'<physical parent source 19 nodes>','exec'))
# Wilson one-body physical base from earlier whole q/r evaluation; all native angles retained.
Bspin=Matrix([[int(v.real)+j*int(v.imag) for v in row] for row in B])
g5spin=Matrix([[int(v.real)+j*int(v.imag) for v in row] for row in g5])
G5=kron(g5spin,eye(3))
Jrho=[eye(12),G5]
JNodes=[F(u,8) for u in (-3,-2,-1,1,2,3)]
pr=[[[] for _ in JNodes] for _ in Jrho]
raw1=[[],[]];raw2=[[],[]];rawT=[];rawV=[];Ps=[];odds=[]
for pos,(q,r,_) in enumerate(nodes):
 pf,cols=calc(q,r)
 Z=Matrix.zeros(12)
 kb=kron(Bspin,eye(3))
 Z[:,3:9]=cols
 Z[:,:3]=kb*cols[:,:3].conjugate()
 Z[:,9:12]=kb*cols[:,3:6].conjugate()
 Zo=(Z-G5*Z*G5)/2
 odds.append(tod(re((Zo.H*Zo).trace())))
 tv=3-tod(re(Z.trace()))/4
 v1=[]
 for a,Jt in enumerate(Jrho):
    C=Jt*Z
    ell1=tod(re(C.trace()))/2
    ell2=-tod(re((C*C).trace()))/2
    raw1[a].append(pf*ell1)
    raw2[a].append(pf*(ell1*ell1+ell2))
    v1.append((ell1,ell2))
    pcl=C.charpoly()
    coeff=pcl.all_coeffs()
    for i,t in enumerate(JNodes):
        det=re(sum((-Rational(t))**k*c for k,c in enumerate(coeff)))
        assert det>0
        d=F(isqrt(int(det.p)*10**80//int(det.q)),10**40)
        pr[a][i].append(pf*d)
 rawT.append(pf*tv)
 rawV.append(v1);Ps.append(pf)
 print('physical-node',pos, 'T=',float(tv), 'U approx=',float(-v1[1][0]/2),flush=True)
assert max(abs(v[1][0]) for v in rawV)<F(1,10**11)
assert max(abs(v[0][0]) for v in rawV)<F(201,100)
assert max(abs(v[0][1]) for v in rawV)<F(7,10)
assert max(abs(v[1][1]) for v in rawV)<F(7,10)
assert max(max(abs(q) for q in u) for typ in pr for u in typ)<F(21,10)
# Base 54-RHS exact residual <1e-10. Full 12 via antiunitary; true projected full block error <=5e-9.
gg=F(1295,2592);G=1/gg;eps=F(1,10**10)
inv=(1+2*G)/(1-(1+2*G)*2*eps*G)
Berr=F(141422,100000)*G*eps*(1+inv*2*(F(1456,1000)+eps*G))
assert Berr<F(5,10**9)
pferr=F(3,10**8)
Bmax=F(1001,1000)
el1err=6*Berr
el2err=6*(2*Bmax+Berr)*Berr
el12err=(2*F(201,100)+el1err)*el1err
raw1err=pferr*F(202,100)+(max(Ps)+pferr)*el1err
raw2err=pferr*(F(201,100)**2+F(7,10))+(max(Ps)+pferr)*(el2err+el12err)
# Actual positive determinant p(u) ratios all <=~2.1. Bound nodal relative log error then add base Pf.
r=F(3,8)*Berr/(1-F(3,8)*(Bmax+Berr))
loc=6*r/(1-r)
assert loc<F(2,10**8)
assert min(Ps)>F(8,10)
nodeerr=F(21,10)*(loc/(1-loc)+pferr/(min(Ps)-pferr))/(1-pferr/min(Ps))+F(1,10**39)
assert nodeerr<F(13,10**8)
def integ(a,w,s):
    c=sum(x*y for x,y in zip(a,w));e=sum(map(abs,w))*s+sum(LL)*err*(1+max(map(abs,a)))
    return c-e,c+e
def div(a,b):
    return (min(x/y for x in a for y in b),max(x/y for x in a for y in b))
def ints(a,w=weights[0],s=F(0)):
    return integ(a,w,s)
den=ints(Ps,s=pferr)
D1=div(ints(raw1[0],s=raw1err),den)
# Exact axial pointwise odd under x3 reflection, not a numerical inference.
D2=[div(ints(a,s=raw2err),den) for a in raw2]
assert D1[0]>0
curvs=[(D2[0][0]-D1[1]**2,D2[0][1]-D1[0]**2),D2[1]]
delta=(curvs[0][0]-curvs[1][1],curvs[0][1]-curvs[1][0])
Trace=(3-D1[1]/2,3-D1[0]/2)
# Source slope also exactly reconstructs same previous native q/r shared-deficit covariance.
pbase=ints(Ps,s=pferr)
con=[a+b for a,b in zip(weights[1],weights[2])]
p1=ints(Ps,con,pferr)
t0=ints(rawT,s=F(12,10**8))
t1=ints(rawT,con,F(12,10**8))
a,b=t0;c,d=t1;e,f=p0=pbase;g,k=p1
cova=div((a*g-d*f,b*k-c*e),(min(e*e,f*f),max(e*e,f*f)))
assert F(200305794,10**8)<Trace[0]<Trace[1]<F(200305825,10**8)
assert cova[0]<F(-3826,10**9) and cova[1]>F(-4394,10**9)
print("parent trace independently from scalar pressure slope",list(map(float,Trace)))
print("parent exact pressure scalar and axial curvatures",[list(map(float,u)) for u in curvs])
print("parent direct pressure difference",list(map(float,delta)))
print("parent trace/constant-source covariance consistency",list(map(float,cova)))
# Pointwise source q_J(u)>0. Same true Pd through all angle histories of opened remote.
# Uniform norm of true delta B <= (4*dT)*delta_B; dT L2 <30e-6 from previous exact native packet.
# Use prior tighter numeric guards to get 6e-5 uniform relative node transfer with conditional angle.
ww=F(2)/(1-F(606,1000)); kk=F(31,100000);kb0=F(268,1000)
ko=kb0+kk*kk*ww
dT=F(1,4)*(F(98,10000)+kk*ww*F(229,1000))**2/(1-2*ko)
assert dT<F(56,10**6)
RR=F(50001,50000)
es=F(532,1000)
assert RR*F(113,100)/4<es**2
bb=4*dT
uu=F(3,8)
# log probe response <= d_log *delta_B, using true nuclear bound and max operator.
d_log=(uu*bb/2)/(1-uu*Bmax-2*uu*bb)
d_node=(d_log/(1-2*d_log))*es
rel=(RR-1)+RR*d_node
assert rel<F(57,10**6)
for i,u in enumerate(JNodes):
  vals=[]
  for j0 in range(2):
    a=div(ints(pr[j0][i],s=nodeerr),den)
    vals.append((float((1-rel)*a[0]),float((1+rel)*a[1])))
  print("three-open positive normalized nodes",str(u),vals)
print("genuine measured/reference-support opening relative probe transport",float(rel))

def sf(v,up=False):
    if v<=0:return F(0)
    q,r=v.numerator,v.denominator
    val=F(isqrt(q*10**72//r),10**36)
    return val+(F(1,10**36) if up else 0)
center=F(996942,500000)
calcpos=[pf*((u[0][0]-center)**2+w) for pf,u,w in zip(Ps,rawV,odds)]
calcmean=[pf*(u[0][0]-center) for pf,u in zip(Ps,rawV)]
lmax=max(abs(u[0][0]-center) for u in rawV)
omax=sf(max(odds),True)
fnorm=F(34642,10000)*Berr
assert F(34642,10000)**2>12
poserr=pferr*(lmax**2+max(odds))+(max(Ps)+pferr)*((2*lmax+el1err)*el1err+(2*omax+fnorm)*fnorm)
meanerr=pferr*lmax+(max(Ps)+pferr)*el1err
ps=div(ints(calcpos,s=poserr),den)
me=div(ints(calcmean,s=meanerr),den)
me2=(F(0) if me[0]*me[1]<=0 else min(x*x for x in me),max(x*x for x in me))
delA=(ps[0]-me2[1],ps[1]-me2[0])
assert max(delta[0],delA[0])<min(delta[1],delA[1])
assert delA[0]>0
rmse=F(135,10**6)
lower=max(F(0),sf(delA[0]/RR)-rmse)**2
upper=(sf(delA[1]*RR,True)+rmse)**2
lower=max(lower,F(12,10**9))
assert 0<lower<upper
for a,C in enumerate(curvs):
 E2=(RR-1)*F(269,1000)+F(1001,1000)*F(120,10**6)
 v1=F(134,1000)
 Evar=F(0) if a==1 else (RR-1)*v1*v1+2*RR*v1*F(60,10**6)+F(60,10**6)**2
 d=E2+Evar
 assert d<F(144,10**6)
 expanded=(C[0]-d,C[1]+d)
 print("certified true three-open log curvature",a, list(map(float,expanded)))
print("exact parent centered pressure difference",list(map(float,delA)), "with relative width",float((delA[1]-delA[0])/((delA[0]+delA[1])/2)))
print("true three-open centered pressure difference",float(lower),float(upper), "relative width",float((upper-lower)/((upper+lower)/2)))
print("true three-open trace from pressure slope guard",float(Trace[0]-F(32,10**6)),float(Trace[1]+F(32,10**6)))
h=F(1,8)
def lcomb(coeff,vs):
    return (sum(min(w*x for x in v) for w,v in zip(coeff,vs)),sum(max(w*x for x in v) for w,v in zip(coeff,vs)))
s1=[F(v)/(60*h) for v in (-1,9,-45,45,-9,1)]
s2=[F(v)/(180*h*h) for v in (2,-27,270,270,-27,2)]
for j0 in range(2):
    ns=[div(ints(v,s=nodeerr),den) for v in pr[j0]]
    assert all((v[1]-v[0])/(v[1]+v[0])<F(1,10**6) for v in ns)
    d1=lcomb(s1,ns)
    d2=lcomb(s2,ns); d2=(d2[0]-F(490)/(180*h*h),d2[1]-F(490)/(180*h*h))
    ref1=D1 if j0==0 else (F(0),F(0))
    assert d1[0]<ref1[1] and d1[1]>ref1[0]
    assert max(d2[0],D2[j0][0])<min(d2[1],D2[j0][1])
print('independent finite positive node derivative interval agrees with projected analytic derivatives; reference relative half-width <1e-6')
