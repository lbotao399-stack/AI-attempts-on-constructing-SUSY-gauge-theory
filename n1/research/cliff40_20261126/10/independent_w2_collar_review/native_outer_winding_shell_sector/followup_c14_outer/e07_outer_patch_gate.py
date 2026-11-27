from decimal import Decimal as D,localcontext
from itertools import product
import numpy as np
A=[np.load(f'e07_outer_patch_mass_{i}.npz') for i in (1,2)]
zz=A[0]['Z']-A[1]['Z']
nDiff=np.sqrt(np.linalg.norm(zz,1)*np.linalg.norm(zz,np.inf))+3e-9
assert nDiff<.001
with localcontext() as c:
 c.prec=65
 RN=[(D('6.275e-12'),D('2.203164e-11')),(D('-4.432e-11'),D('-2.828e-11'))]
 U=[(D('.002277435380911891'),D('.002277455397928499')),(D('.002277437185721154'),D('.002277457159584648'))]
 N=[(min(x*y for x,y in product(r,u)),max(x*y for x,y in product(r,u)))for r,u in zip(RN,U)]
 K=[D('2.746e-13'),D('4.066e-13')]; L=[D('5.035e-6'),D('5.005e-6')]
 ratio0=[D('.99999208'),D('1.00001005')]
 tv=D('0.000502')
 rhonode=(1-2*tv/(1-2*D('.36')))**(-4)-1
 # Atomic q denominator cubature may be signed. Inflate by its absolute-weight total, not positivity of physical D.
 rhoall=rhonode*D('1.04')*D('.002430')/min(u[0] for u in U)+D('1e-8')
 pi0=D('3.14159265358979323846264338327950288419716939937510')
 pi1=pi0+D('1e-49')
 masses=[D(str(float(a['mass'])))for a in A]
 barefull=D('.002380396344231899')
 print('true local isolated block difference bound, full domain normalized density deviation bound',nDiff,rhoall)
 for tag,b in (('matched_pair',D('.00004')),('two_individual_signs',D('.00025'))):
  e=2*(2*b-b*b).sqrt(); chord=(2*b).sqrt()
  dirs=[tuple((x+sig*e*k)/(y+sgn*e*l)for x,y,sig,sgn in product(n,u,(-1,1),(-1,1)))for n,u,k,l in zip(N,U,K,L)]
  r1,r2=[(min(v),max(v))for v in dirs]
  capD1=e*L[0]/U[0][0]; capD2=e*L[1]/U[1][0]
  lp=4*e*D(str(nDiff))/(1-e*D('.36'))
  a_lo=ratio0[0]*(-lp).exp()*(1-capD1)/(1+capD2)
  a_hi=ratio0[1]*lp.exp()*(1+capD1)/(1-capD2)
  pair=(r2[0]+a_lo*r1[0],r2[1]+a_hi*r1[1])
  bareLo=4/(3*pi1)*(2-b).sqrt()*b*b.sqrt()*(-48*b).exp()
  bareHi=4/(3*pi0)*D(2).sqrt()*b*b.sqrt()
  mu=[]
  for j,w in enumerate(masses):
   cd=(capD1,capD2)[j]; v=D('.296')*e
   qlow=bareLo/barefull*(1-v)**4/(w+D('4e-7'))*(1-cd)/(1+rhoall)
   qhi=bareHi/barefull*(1+v)**4/(w-D('4e-7'))*(1+cd)/(1-rhoall)
   mu.append((qlow,qhi))
  print(tag,'w_min',1-b,'true cap chord',chord,'E norm limit',e)
  print('strict original conditional ratio intervals t1,t2',r1,r2)
  print('true density ratio bounds and paired relative sum',a_lo,a_hi,pair)
  print('original AP actual conditional cap masses t1,t2',mu)
  assert r1[0]>0>r2[1]
  if tag=='matched_pair':assert pair[1]<0
