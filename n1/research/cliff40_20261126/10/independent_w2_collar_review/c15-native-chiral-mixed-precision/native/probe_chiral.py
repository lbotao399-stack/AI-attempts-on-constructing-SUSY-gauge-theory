from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
txt=(p/'old_pressure.py').read_text().split('Jrho=')[0]
exec(compile(txt,'<native two-link exact B>','exec'))
m=F(47,100);xs1=(-m,-m/2,m/2,m);zero=F(0)
cweights=(1/(6*m),-4/(3*m),4/(3*m),-1/(6*m))
for deg in range(4): assert sum(w*z**deg for w,z in zip(cweights,xs1))==int(deg==1)
L=sum(map(abs,cweights));assert L==F(300,47)
assert 4*L*L+8*L*F(3003,1000)<317
assert 4*L*L+8*L<215
tol=F(31,10**10)
assert 317*tol+4*(L*tol)**2<F(1,10**6)
assert F(4726,10000)-m>0
Bmax=F(1001,1000)
assert 1-m*Bmax>F(529,1000)
pts=sorted({tuple(sorted((a,b))) for a in xs1 for b in xs1}|{tuple(sorted((a,zero))) for a in xs1})
aD={z:[] for z in pts};pA=[]
rot=kron(Bspin,eye(3));cp0=[]
assert G5==Matrix.diag(*([-1]*6+[1]*6))
def small(J):
 raw=re(J.det(method="domain-ge"));assert raw>0
 return F(isqrt(int(raw.p)*10**80//int(raw.q)),10**40)
for k,(q,r,_) in enumerate(nodes):
 pf,cols=calc(q,r)
 Sg=Matrix.zeros(12)
 Sg[:,3:9]=cols;Sg[:,:3]=rot*cols[:,:3].conjugate();Sg[:,9:]=rot*cols[:,3:6].conjugate()
 cp0.append(Sg)
 for z in pts:
    u,v=map(Rational,z)
    J=Matrix.diag(*([v]*6+[u]*6))
    aD[z].append(pf*small(eye(12)+J*Sg))
 pA.append(pf)
 print('original parent chiral node',k,flush=True)
assert min(pA)>F(8,10)
assert max(max(x) for x in aD.values())<F(5,2)
# Original integer 54-RHS residual from helper, true projected norm gap and antiunitary fill.
g=F(1295,2592);G=1/g;ef=F(1,10**10)
inv=(1+2*G)/(1-(1+2*G)*2*ef*G)
be=F(141422,100000)*G*ef*(1+inv*2*(F(1456,1000)+ef*G))
assert be<F(5,10**9)
pferr=F(3,10**8)
tau=m*be/(1-m*(Bmax+be))
lg=6*tau/(1-tau)
assert lg<F(27,10**9)
maxabs=F(5,2)*(lg/(1-lg)+pferr/(min(pA)-pferr))/(1-pferr/min(pA))+F(1,10**39)
assert maxabs<F(2,10**7)
def integ(a,ep):
 vals=weights[0]
 y=sum(q*w for q,w in zip(a,vals))
 ev=sum(map(abs,vals))*ep+sum(LL)*err*(1+max(map(abs,a)))
 return (y-ev,y+ev)
def div(a,b):
 return min(q/r for q in a for r in b),max(q/r for q in a for r in b)
def combine(ws,ivs):
 return sum(min(t*u for u in iv) for t,iv in zip(ws,ivs)),sum(max(t*u for u in iv) for t,iv in zip(ws,ivs))
zA=integ(pA,pferr)
Qp={z:div(integ(v,maxabs),zA) for z,v in aD.items()}
der=combine(cweights,[Qp[tuple(sorted((u,zero)))] for u in xs1])
wts=[a*b for a in cweights for b in cweights]
d2=combine(wts,[Qp[tuple(sorted((u,v)))] for u in xs1 for v in xs1])
da=(4*(d2[0]-der[1]**2),4*(d2[1]-der[0]**2))
assert 0<der[0]<der[1]<1
assert max(da[0],F(1396171,10**12))<min(da[1],F(1398317,10**12))
# Verified previous actual full-open remote source bound gives all mixed positive nodes.
ww=F(2)/(1-F(606,1000));kk=F(31,100000);kb0=F(268,1000)
kk1=kb0+kk*kk*ww
dT=F(1,4)*(F(98,10000)+kk*ww*F(229,1000))**2/(1-2*kk1)
RR=F(50001,50000)
es=F(532,1000)
assert RR*F(113,100)/4<es**2
bb=4*dT
d_log=(m*bb/2)/(1-m*Bmax-2*m*bb)
rp=(RR-1)+RR*(d_log/(1-2*d_log))*es
assert rp<F(74,10**6)
expQ={z:((1-rp)*v[0],(1+rp)*v[1]) for z,v in Qp.items()}
assert all(v[0]>0 and (v[1]-v[0])/(v[1]+v[0])<F(75,10**6) for v in expQ.values())
for z in pts:print('native three-open mixed probe',str(z),tuple(map(float,expQ[z])))
print('direct parent mixed-node variance-difference bracket',tuple(map(float,da)))
print('actual derivative accepted slope parent',tuple(map(float,der)))
print('verified relative three-open mixed normalized node transfer',float(rp))
print('uniform ratio numerical precision coefficients',float(4*L**2+8*L*F(3003,1000)),float(4*L**2+8*L))

# Pin one actual connected physical field at which contact is certified nonzero.
iz=max(range(19),key=lambda i: re((cp0[i][6:12,:6].H*cp0[i][6:12,:6]).trace()))
Bs=(cp0[iz]+G5*cp0[iz].H*G5)/2
Mp=Bs[6:12,6:12];Mm=Bs[0:6,0:6];Xc=Bs[6:12,:6]
assert Bs[:6,6:12]==-Xc.H
h0=Rational(47,200)
Ap=eye(6)+h0*Mp;Am=eye(6)+h0*Mm
W0=eye(12)+h0*Bs
R0=eye(6)+h0*h0*Am.inv(method="DM")*Xc.H*Ap.inv(method="DM")*Xc
assert W0.det(method="domain-ge")==Ap.det(method="domain-ge")*Am.det(method="domain-ge")*R0.det(method="domain-ge")
ss=tod(re((Xc.H*Xc).trace()))
# Effective source error in Frobenius ≤sqrt(6)*Berr, actual guard sqrt6<2.45.
ee=F(245,100)*be
from math import sqrt
print("same physical node actual cross-block squared Frobenius centered",float(ss),"; replay node geometry",nodes[iz][:2])
print("source squared-norm uncertainty less than",float((2*F(1,10)+ee)*ee))
assert ss<F(1,100)
assert ss>(F(1,10**6)+ee)**2
print("exact Pf contact block factorization and strict physical contact witness verified")
assert ss<F(2061,10**6)**2
s_err=(2*F(2061,10**6)+ee)*ee
assert s_err<F(45,10**12)
h0=F(47,200)
lo=(h0*h0/2)*(ss-s_err)/((1+h0*Bmax)**2*(1+h0*h0*Bmax**2))
hi=(h0*h0/2)*(ss+s_err)
assert F(72,10**9)<lo<hi<F(118,10**9)
print('directed finite original log-odds witness',float(lo),float(hi))
