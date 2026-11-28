from fractions import Fraction as F
from math import comb,isqrt
def sqrt_hi(x):
 a,b=x.numerator,x.denominator
 return F(isqrt(a*10**68//b)+1,10**34)
def sqrt_lo(x):return sqrt_hi(x)-F(1,10**34)
mm=[F(v) for v in ['.1244279180','.0126219762','.00175370788','.000306512117','.000064066672','.000015486145']]
d={2*j:4**j*mm[j-1] for j in range(1,7)}
for j in range(3,12,2):d[j]=sqrt_hi(d[j-1]*d[j+1])
def ang(p,k):
    n=12-p
    ret=sum(comb(j+p-1,p-1)*k**j*d[j+p] for j in range(n))
    r=2*k
    return ret+k**n*d[12]*sum(comb(n+p-1,p-1-h)*r**h/(1-r)**(h+1) for h in range(p))
ka=F('0.303');kab=F('0.00053');kca=F('0.00370');kcb=F('0.00311')
kcd=F('0.00467');kd=F('0.304')
fa=F('0.229');fb=F('0.0165');fc=F('0.0247')
WA=2/(1-2*ka)
kb1=ka+kab**2*WA
WB=2/(1-2*kb1)
kcb1=kcb+kca*WA*kab
fcB=fb+kab*WA*fa
cap=ka+kca*kca*WA+kcb1*kcb1*WB
WD=2/(1-2*kd)
def rr(delta):
    W_C=delta/(1-ka*delta)
    e=WD*W_C*kcd**2
    c=8*e/(1-e)
    return 1/(1-2*c)
Rfull=rr(F(2));Rann=rr(F(3,5))
assert Rfull<F('1.0093') and Rann<F('1.0027')
RD=F('1.000116')
L4a=sqrt_hi(sqrt_hi(RD*ang(4,ka)))
L4b=sqrt_hi(sqrt_hi(RD*ang(4,kb1)))
F4=fc+kca*fa*L4a+kcb1*fcB*L4b
Efull=F4**2*sqrt_hi(Rfull*ang(2,cap))
Fsup=fc+kca*fa*WA+kcb1*fcB*WB
Eann=Fsup**2*F(3,5)/(1-cap*F(3,5))
DL=F('0.000000799738');DU=F('0.00000216038')
def pressure(R,e):
    e0=sqrt_hi(F(5,4))*e
    low=sqrt_lo(DL/R)-e0
    assert low>0
    return low**2,(sqrt_hi(DU*R)+e0)**2
v_all=pressure(Rfull,Efull);v_ann=pressure(Rann,Eann)
assert v_all[0]>F(28,10**9)
assert v_ann[0]>F(25,10**9)
a=F(63,65);b=F(16,65)
assert a*a+b*b==1 and F('.2')<2*b<F('.6')
assert 1-a>F('.005') and 1-a*a>F('.06')
print('whole D angular L4 controls (true matched Pf):',float(L4a),float(L4b))
print('pressure response nuclear L2 full; joint annulus uniform:',float(Efull),float(Eann))
print('actual six-open centered Delta:',list(map(float,v_all)))
print('uniform 2-noncentral held or annealed Delta:',list(map(float,v_ann)))
print('true mixed-Pf RN spread full / ann:',float(Rfull),float(Rann))

m=F(47,100);bm=F(1001,1000)
sp=Fsup**2*2/(1-2*cap)
cp=(m/2)/(1-m*(bm+sp))
zfull=(Rfull-1)+Rfull*cp*Fsup**2*sqrt_hi(Rfull*ang(2,cap))/(1-cp*sp)
ca=(m/2)/(1-m*(bm+Eann))
zann=(Rann-1)+Rann*ca*Eann/(1-ca*Eann)
assert zfull<F('.01') and zann<F('.0016')
print('root-invariant actual same-D positive probe relative transfer full/ann',float(zfull),float(zann))
