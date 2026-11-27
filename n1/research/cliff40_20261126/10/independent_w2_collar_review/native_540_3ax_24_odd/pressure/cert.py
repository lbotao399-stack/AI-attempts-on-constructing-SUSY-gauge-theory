from check import F,mg,ln,bessel,mu,muh,z
from mixed import *
from math import factorial,comb
import json
k=21;l=8; J=72; K=132
def coef(shift,scale):
 lo=F(k*k+l*l,4);dx=F(k*l,2); hi=lo+dx
 p=[F(0)]*(J+1)
 for n in range(J+1):
  t=scale/F(factorial(n)*factorial(n+shift))
  for j in range(n+1): p[j]+=t*comb(n,j)*lo**(n-j)*dx**j
 r=scale*hi**(J+1)/F(factorial(J+1)*factorial(J+1+shift))/(1-hi/((J+2)*(J+2+shift)))
 return p,r
def integral(p,err,degree):
 e=[F(k**n,factorial(n)) for n in range(K+1)]
 er=F(k**(K+1),factorial(K+1))/(1-F(k,K+2))
 center=sum(t*a*mg(i+j+degree) for i,t in enumerate(e) for j,a in enumerate(p))
 width=er*(sum(p)+err)+sum(e)*err
 return center-width,center+width
zp,ze=coef(1,F(1));ap,ae=coef(2,F(1,2))
Zlo,Zhi=integral(zp,ze,0)
u,v=integral(zp,ze,1); ma,mb=u/Zhi,v/Zlo
u,v=integral(zp,ze,2); rlo,rhi=(4*u/Zhi-1)/3,(4*v/Zlo-1)/3
a,b=integral(ap,ae,0);c,d=integral(ap,ae,1)
cla,clb=(l*a+k*c)/Zhi,(l*b+k*d)/Zlo
assert 0<ma<mb<1 and 0<rlo<rhi<1 and 0<cla<clb<1
lo=lambda x:F((10**20*x).__floor__(),10**20)
hi=lambda x:F((10**20*x).__ceil__(),10**20)
ma,mb,cla,clb,rhi=lo(ma),hi(mb),lo(cla),hi(clb),hi(rhi)
Dp=2*k*mb+l*clb-ln(Zlo)[0]
Du=29*muh-ln(z)[0]
base=8*sum(n*mu**i*ma**j*cla**p for (i,j,p),n in tab.items())-nP*Dp-nU*Du
lA,lB=bessel(2,32)[0],bessel(1,32)[1]
C=F(0)
for row,n in rows.items():
 h=lo(8*sum(c*mu**i*ma**j for (i,j),c in row))
 tg=64*F(3,4)*sum(c*(1-(1-4*mu/29)**i*rhi**j) for (i,j),c in row)
 C+=n*(ln(2*bessel(1,h)[0]/h)[0]+lA/lB*tg/64)
p=(base+C)/(3*N**3)
print(json.dumps(dict(p0_lower=float(p),prior=4.538521549472854,pair_marginal_mean=float(ma),pair_corr=float(cla),pair_marginal_second_multiplier=float(rhi),pair_blocks=nP,free_unpaired=nU,integrated=len(mixed)),indent=2))
assert p>F('4.55832397559')
aux=F('3.284345877')
chi=(p-aux)/F(25,16)
B=(12+F(3,1259712))*(3-chi)/4
assert chi>F('.8153') and B<F('6.555')
print(json.dumps(dict(native_strip_aux_pinned_upper=float(aux),combined_chi2_lower=float(chi),combined_B_upper=float(B),ambient_spectral_gate=False),indent=2))
