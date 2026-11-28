from pathlib import Path
from fractions import Fraction as F
from math import comb,isqrt
p=Path(__file__).resolve().parent
src=(p/'a_base.py').read_text().split('basew=weights[0]')[0]
src=src.replace('for k in (0,19,38,57,76,95)','for k in range(0,len(mid),19)')
exec(compile(src,'<actual isolated connected native B weight>','exec'))
ref=iq(Pnode,weights[0],epf)
mm=[]
for i in range(1,7):
    R1=[sum((-1)**k*comb(i,k)*weights[k][j] for k in range(i+1)) for j in range(19)]
    R2=[sum((-1)**k*comb(i,k)*(weights[k+6] if k else weights[0])[j] for k in range(i+1)) for j in range(19)]
    v=iq(Pnode,[a+b for a,b in zip(R1,R2)],epf)
    mm.append(v[1]/ref[0])
print('actual isolated two-link native Xq^k+Xr^k upper', list(map(float,mm)))
def sqrt_hi(v):
    a,b=v.numerator,v.denominator
    return F(isqrt(a*10**68//b)+1,10**34)
d={2*i:4**i*mm[i-1] for i in range(1,7)}
for i in range(3,12,2):d[i]=sqrt_hi(d[i-1]*d[i+1])
# Native physical outer expansion constants from exact endpoint receipt.
k=F(53,100000);kf=F(303,1000)
WA=2/(1-2*kf);WB=WA
u=WA*WB*k*k
half=8*u/(1-u)
RR=1/(1-2*half)
assert RR<F(10002,10000)
kap=kf+k*k*WA
tailr=2*kap
RMS2=sum((j+1)*kap**j*d[j+2] for j in range(10))+(11/(1-tailr)+tailr/(1-tailr)**2)*kap**10*d[12]
Bsource=(F(165,10000)+k*WA*F(229,1000))**2
Bdelta=Bsource*sqrt_hi(RR*RMS2)
assert Bdelta<F(37,10**5)
rms=sqrt_hi(F(5,4))*Bdelta
DL=F(13961710,10**13);DU=F(13983167,10**13)
def sqrt_lo(v):return sqrt_hi(v)-F(1,10**34)
LL=(sqrt_lo(DL/RR)-rms)**2
UU=(sqrt_hi(DU*RR)+rms)**2
assert sqrt_lo(DL/RR)>rms
assert LL>F(54,10**8)
assert UU<F(257,10**8)
print('true four-open normalizer RN max/min bound',float(RR))
print('angle-weighted W_B RMS bound',float(sqrt_hi(RR*RMS2)),', physical Schur L2 nuclear perturb',float(Bdelta))
print('actual four-open centered pressure Delta interval',float(LL),float(UU))
# Pressure node transport on genuine full B, conditional on every A:
# log f shift ≤u/2·||delta B||1 / [1-u Bmax-u sup||delta B||1].
m=F(47,100);Bm=F(1001,1000)
sup=Bsource*2/(1-2*kap)
dl=m/2/(1-m*(Bm+sup))
resp=(RR-1)+RR*dl*Bdelta/(1-dl*sup)
assert resp<F(32,10**5)
print('same-support three/14 normalized positive-node relative transport upper',float(resp))

