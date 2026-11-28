from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
s=(p/'source.py').read_text().split('import mpmath as mp')[0]
s=s.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))',
'ep=[ix((0,1,0,0)),ix((0,2,0,0)),ix((0,1,1,0)),ix((0,2,1,0)),ix((3,4,3,3)),ix((3,5,3,3))]')
s=s.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,72));E[ep]=np.eye(72).reshape(6,4,3,72)')
exec(compile(s,'<original native AP residual>','exec'))
M=Z[ep].reshape(72,78)
for tag,mat in [('A K',M[:48,:48]),('B K',M[48:,48:72]),('AB K',M[48:,:48]),('F A',M[:48,72:]),('F B',M[48:,72:])]:
 print(tag,'s',np.linalg.norm(mat,2),'f',np.linalg.norm(mat,'fro'),flush=True)

e=((0,1,0,0),1);f=((0,1,1,0),1);g0=((3,4,3,3),1)
def sh(x,a):return tuple((i+(j==a))%6 for j,i in enumerate(x))
fc={a:set() for a in (e,f,g0)}
for x0,a,b in ((x0,a,b) for x0 in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
    es={(x0,a),(sh(x0,a),b),(sh(x0,b),a),(x0,b)}
    for c in fc:
        if c in es:fc[c].add((x0,a,b))
assert len(set(ep))==6 and all(len(v)==6 for v in fc.values())
assert len(fc[e]&fc[f])==1 and not (fc[g0]&(fc[e]|fc[f]))
print("full original Wilson geometry: two connected, one remote, six distinct endpoints")
from sympy import Matrix,Rational,I as ic,eye,re
from math import isqrt
def gp(rr,ii):
 rr=rr.astype(object);ii=ii.astype(object)
 G=rr.T@rr+ii.T@ii;H=rr.T@ii-ii.T@rr
 for _ in range(6):G,H=G@G-H@H,G@H+H@G
 assert all(z==0 for z in np.diag(H))
 return sum(map(int,np.diag(G)))
zz=tuple(v[ep].reshape(72,78) for v in x)
def exact_sub(R,C):
 return tuple(v[np.ix_(list(R),list(C))] for v in zz)
Aa=range(48);Bb=range(48,72);Cc=range(72,78)
gg=F(1295,2592);solver=F(1,10**10)/gg
for R,C,t in ((Aa,Aa,F(303,1000)),(Bb,Bb,F(268,1000)),(Bb,Aa,F(31,100000))):
 a,b=exact_sub(R,C)
 assert F(gp(a,b),dd**128)<(t-solver)**128
def fn(R,C):
 a,b=exact_sub(R,C)
 return F(sum(int(v)*int(v) for z in (a,b) for v in z.flat),dd*dd)
assert fn(Aa,Cc)<(F(229,1000)/F(141422,100000)-solver)**2
assert fn(Bb,Cc)<(F(98,10000)/F(141422,100000)-solver)**2
assert F(141422,100000)**2>2
assert fn(Bb,Aa)>(F(8,10000)+solver)**2
print('exact native directed projected norm guards: A<.303 B<.268 cross<.00031, nonzero cross Frobenius>.0008, source F A<.229, F g<.0098')
# Exact normalized Pf single-remote-link polynomial; color common isotropy at original I exterior.
Nn=[v for v in Bb if v%3]
rr,ii=exact_sub(Nn,Nn)
KS=Matrix([[(int(rr[s,t])+ic*int(ii[s,t]))/Rational(dd) for t in range(16)] for s in range(16)])
def qr(q0,q1):
 R=Matrix([[0,0,0],[0,-2*q1*q1,-2*q0*q1],[0,2*q0*q1,-2*q1*q1]])
 D=Matrix.zeros(24)
 for s in range(4):
  for t in range(4):
   pl=Rational(int(2*plus[1,s,t].real),2)+ic*Rational(int(2*plus[1,s,t].imag),2)
   mn=Rational(int(2*minus[1,s,t].real),2)+ic*Rational(int(2*minus[1,s,t].imag),2)
   for a in range(3):
    for b in range(3):
     D[3*s+a,12+3*t+b]=-mn*R[a,b]
     D[12+3*s+a,3*t+b]=-pl*R[b,a]
 ix=[j for j in range(24) if j%3]
 d0=re((eye(16)+D.extract(ix,ix)*KS).det(method='domain-ge'))
 assert d0>0
 return F(isqrt(int(d0.p)*10**80//int(d0.q)),10**40)
ns=[qr(a,b) for a,b in [(Rational(0),Rational(1)),(Rational(3,5),Rational(4,5)),(Rational(1),Rational(0))]]
a0,a1,a2=(F(int(x.p),int(x.q)) for x in Matrix([[1,a,a*a] for a in [0,Rational(9,25),1]]).inv()*Matrix(ns))
assert 0<a1 and abs(a2)<F(5,1000)
# True Pf node perturbations <=3e-8 and projective Lagrange sum <3.1 (previous exact packet).
l0=a0-abs(a2)-F(31,10)*F(3,10**8)
u0=a0+a1+abs(a2)+F(31,10)*F(3,10**8)
assert l0>F(9,10) and u0/l0<F(113,100)
wa=F(2)/(1-F(606,1000));k=F(31,100000);kb=F(268,1000)
ko=kb+k*k*wa
wb0=F(2)/(1-2*kb)
eps=wb0*wa*k*k
# Rank 8 of B update; central positive log Pf ratio <=(8/2)*eps/(1-eps).
c=4*eps/(1-eps)
Rfactor=1/(1-2*c)
assert c<F(85,10**7) and Rfactor<F(100002,100000)
dT=F(1,4)*(F(98,10000)+k*wa*F(229,1000))**2/(1-2*ko)
# Wilson identity E δ_B² <=1/4; actual one-link Pf correction spread <1.13.
en=Rfactor*F(113,100)/4
assert dT*dT*en<F(30,10**6)**2
sdT=wa*F(229,1000)**2/4
dMean=F(30,10**6)+(Rfactor-1)*sdT
assert dMean<F(32,10**6)
# Entire expanded actual covariance criterion, with v original shared physical deficit.
vhi=F(1827,10**6)
# First term via Cauchy for dT and actual Var_nu v, at most R times product Var.
assert Rfactor*vhi<F(43,1000)**2
# Second term is raw centered RN difference plus product of mean shifts.
dcov=F(30,10**6)*F(43,1000)+(Rfactor-1+(Rfactor-1)**2)*sdT*F(43,1000)
assert dcov<F(134,10**8)
assert F(-38,10**7)+dcov<F(-24,10**7)
assert F(-126,10**6)+2*dMean<F(-62,10**6)
print('true isolated remote Pf radial nodal weights',*[float(v) for v in ns],'; spread <1.13')
print('native mixed block half-log Pf spread parameter',float(c))
print('remote opening mean perturbation <32e-6, covariance perturbation <1.34e-6')
print('full three-link real Cov < -2.4e-6 and matched release mean shift <-62e-6')

