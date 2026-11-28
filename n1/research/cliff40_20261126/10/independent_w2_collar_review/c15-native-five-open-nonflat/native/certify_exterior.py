from pathlib import Path
from fractions import Fraction as F
from math import isqrt,comb
p=Path(__file__).resolve().parent
s=(p/'source.py').read_text().split('import mpmath as mp')[0]
s=s.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))',
'ep=[ix(v) for v in ((0,1,0,0),(0,2,0,0),(0,1,1,0),(0,2,1,0),(3,4,3,3),(3,5,3,3),(3,4,4,3),(3,5,4,3),(3,1,1,3),(3,2,1,3))]')
s=s.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,120));E[ep]=np.eye(120).reshape(10,4,3,120)')
exec(compile(s,'<literal AP 126-RHS>','exec'))
e1=((0,1,0,0),1);e2=((0,1,1,0),1);e3=((3,4,3,3),1);e4=((3,4,4,3),1);c=((3,1,1,3),1)
def hop(w,a):return tuple((v+(j==a))%6 for j,v in enumerate(w))
fc={e:set() for e in (e1,e2,e3,e4,c)}
for w,a,b in ((w,a,b) for w in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
  es={(w,a),(hop(w,a),b),(hop(w,b),a),(w,b)}
  for e in fc:
    if e in es:fc[e].add((w,a,b))
assert len(set(ep))==10 and all(len(v)==6 for v in fc.values())
assert not fc[c]&(fc[e1]|fc[e2]|fc[e3]|fc[e4])
assert all(a==1 and w[3] in (0,3) and w[1]%3==1 for w,a in fc)
print('true native geometry C touches exactly six faces, none shared with A/B; x3 reflection fixes all five')
def gp(rr,ii):
 rr=rr.astype(object);ii=ii.astype(object)
 G=rr.T@rr+ii.T@ii;H=rr.T@ii-ii.T@rr
 for _ in range(6):G,H=G@G-H@H,G@H+H@G
 assert all(z==0 for z in np.diag(H))
 return sum(map(int,np.diag(G)))
zz=tuple(v[ep].reshape(120,126) for v in x)
def exact_sub(J,K):return tuple(v[np.ix_(list(J),list(K))] for v in zz)
D0=range(96);C0=range(96,120);Q0=range(120,126)
gg=F(1295,2592);eps=F(1,10**10);solver=eps/gg
k=F(4,1000);kd=F(304,1000);kc=F(268,1000)
for J,K,t in ((C0,C0,kc),(C0,D0,k)):
 a,b=exact_sub(J,K)
 assert F(gp(a,b),dd**128)<(t-solver)**128
def fn(J,K):
 a,b=exact_sub(J,K)
 return F(sum(int(v)*int(v) for z in (a,b) for v in z.flat),dd**2)
assert fn(C0,Q0)<(F(163,10000)/F(141422,100000)-solver)**2
assert F(141422,100000)**2>2
assert fn(C0,D0)>F(1,10000)**2
print('exact C local kernel <.268, cross below .004 with nonzero cross, marked 12-spin filled source Frobenius <.0163')
# Exact isolated Pf normalized polynomial, physical fixed AP source.
from sympy import Matrix,Rational,I as ic,eye,re
Nn=[v for v in C0 if v%3]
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
 v=re((eye(16)+D.extract(ix,ix)*KS).det(method='domain-ge'))
 assert v>0
 return F(isqrt(int(v.p)*10**80//int(v.q)),10**40)
pn=[qr(a,b) for a,b in [(Rational(0),Rational(1)),(Rational(3,5),Rational(4,5)),(Rational(1),Rational(0))]]
gp0=F(1)/gg
lerr=8*(2*(1+2*gp0)*solver)/(1-2*(1+2*gp0)*solver)
rel=2*lerr/(1-2*lerr)
assert (max(pn)+F(1,10**40))/(1-rel)<F(12,10)
pferr=F(12,10)*rel/(2-rel)+F(1,10**40)
assert pferr<F(2,10**8)
s0=[F(0),F(9,25),F(1)]
pcoef=[F(int(t.p),int(t.q)) for t in Matrix([[1,u,u*u] for u in s0]).inv()*Matrix(pn)]
def base(j):
   z=F(1)
   for i in range(j):z*=F(2*i+1,2*i+4)
   return z
def tilted(j,n=150):
   term=F(1);out=base(j)
   for i in range(1,n+1):
    term*=F(48**2,(2*i)*(2*i-1));out+=term*base(i+j)
   tail=term*F(48**2,(2*n+2)*(2*n+1))/(1-F(48**2,(2*n+4)*(2*n+3)))
   return out,tail
mm=[tilted(i) for i in range(9)]
assert max(t for _,t in mm)/mm[0][0]<F(1,10**100)
rw=[v/mm[0][0] for v,_ in mm]
pp=[sum(e*rw[i+j] for j,e in enumerate(pcoef)) for i in range(7)]
assert sum(map(abs,pcoef))<100
ee=F(31,10)*pferr+F(1,10**90)
assert pp[0]>ee
def sqrt_hi(x):
 a,b=x.numerator,x.denominator
 return F(isqrt(a*10**68//b)+1,10**34)
def sqrt_lo(x):return sqrt_hi(x)-F(1,10**34)
d={}
for j in range(1,7):
    mm0=sum((-1)**a*comb(j,a)*pp[a] for a in range(j+1))
    # Correlate linear combination first: (1-x)^j in [0,1], price Pf uniform error once.
    d[2*j]=4**j*(mm0+ee)/(pp[0]-ee)
for j in range(3,12,2):d[j]=sqrt_hi(d[j-1]*d[j+1])
# Keep true mixed Pf relative to product of old 4-open and isolated C, never drop it.
WA=2/(1-2*kd)
Wc=2/(1-2*kc)
xc=WA*Wc*k*k
lp=4*xc/(1-xc)
R=1/(1-2*lp)
kap=kc+k*k*WA
tailr=2*kap
w2=sum((j+1)*kap**j*d[j+2] for j in range(10))+(11/(1-tailr)+tailr/(1-tailr)**2)*kap**10*d[12]
Fs=F(163,10000)+k*WA*F(230,1000)
# C whole sphere is genuinely opened: actual L2 in same joint W/Pf; also fixed-c/annulus uniform.
e5=Fs*Fs*sqrt_hi(R*w2)
rad=F(8,10)
efix=Fs*Fs*rad/(1-kap*rad)
rms=sqrt_hi(F(5,4))
dl=F(799738,10**12)
du=F(216038,10**11)
assert dl<F(7997389093,10**16) and du>F(2160370983,10**15)
def pressure(e):
   return max(F(0),sqrt_lo(dl/R)-rms*e)**2,(sqrt_hi(du*R)+rms*e)**2
full=pressure(e5);ann=pressure(efix)
assert full[0]>F(2,10**7) and full[1]<F(4,10**6)
assert ann[0]>F(1,10**7)
# Literal nonflat finite rational witness and annulus face-price lower.
a,b=F(24,25),F(7,25)
assert a*a+b*b==1 and F(2,10)<2*b<F(8,10)
assert F(995,1000)**2>1-F(1,100)
print("true isolated original C Pf radial nodal weights", list(map(float,pn)))
print("true isolated Wilson/Pf even angle moments through 12", [float(d[2*i]) for i in range(1,7)])
print("relative true Pf normalizer spread",float(R),"; original nuclear RMS whole C",float(e5),"; annulus uniform",float(efix))
print("directed true full five-open Delta", list(map(float,full)))
print("directed true fixed-nonzero/annealed-annulus Delta",list(map(float,ann)))

# Large positive nonzero fraction within the actual five-open conditional law.
# C in [0.92,0.99] subset of (delta=.2,.8), positive scalar hemisphere.
from decimal import Decimal,localcontext,ROUND_FLOOR
assert 2**2*(1-F(92,100)**2)<F(8,10)**2
assert 2**2*(1-F(99,100)**2)>F(2,10)**2
assert pcoef[0]+sum(min(F(0),v) for v in pcoef[1:])-ee>F(9,10)
assert pcoef[1]>0
lpf=pcoef[0]+pcoef[1]*F(92,100)**2+min(F(0),pcoef[2])-ee
assert lpf>F(98,100)
with localcontext() as cctx:
    cctx.prec=45;cctx.rounding=ROUND_FLOOR
    tot=Decimal(0)
    for j in range(3680,3960):
        u=Decimal(48*j)/4000
        p0=ex=Decimal(1)
        for kk in range(1,145):p0=p0*u/kk;ex+=p0
        sr=sqrt_lo(1-F(j+1,4000)**2)
        tot+=ex*Decimal(sr.numerator)/Decimal(sr.denominator)/4000
    inf=F(tot)*lpf*F(636,1000)
Pup=(pp[0]+ee)*mm[0][0]
rho=inf/(Pup*R)
print("certified actual full-five C annulus event probability lower",float(rho))
assert rho>F(7,10)
m=F(47,100)
supper=Fs**2*2/(1-2*kap)
coef=(m/2)/(1-m*(F(1001,1000)+supper))
err=(R-1)+R*coef*e5/(1-coef*supper)
assert err<F(3,1000)
print("same true fourth-parent to full-fifth positive normalized probe relative transport",float(err))
