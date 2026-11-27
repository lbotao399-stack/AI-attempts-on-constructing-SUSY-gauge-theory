from decimal import Decimal as D,localcontext
from itertools import product
from pathlib import Path
import re
num=r'([-+0-9.eE]+)'
with localcontext() as c:
 c.prec=65
 raw=[]; dens=[]
 for i in (1,2):
  s=Path(f'e07_outer_v_full_{i}.txt').read_text()
  raw.append(tuple(map(D,re.search('actual seven-link ratio '+num+' '+num,s).groups())))
  dens.append(tuple(map(D,re.search('actual native uncut seven-link denominator interval in common bare Wilson normalization scale '+num+' '+num,s).groups())))
 assert raw[0][0]>0>raw[1][1] and min(dens[0])>0 and min(dens[1])>0
 dh=D('-.000055902197393591522268833049020294268')-D('-.00005775381823562063392914012809854064')
 eh=D('2e-7')
 a=( (dh-eh).exp()*dens[0][0]/dens[1][1], (dh+eh).exp()*dens[0][1]/dens[1][0] )
 pp=[r2+x*r1 for r1,r2,x in product(*raw,a)]
 print('actual full-v exterior t1/t2 density ratio',a,'actual raw pair-v ratio',(min(pp),max(pp)))
 for mode,mm,cap in [
  ('smaller matched',('6.1772e-5','6.6683e-5'),(('4.117e-12','2.419e-11'),('-4.752e-11','-2.508e-11'))),
  ('wider individual',('.0009252','.0010754'),(('8.829e-13','2.743e-11'),('-5.231e-11','-2.029e-11')))]:
  masses=tuple(map(D,mm)); cp=[tuple(map(D,b))for b in cap]; out=[]
  for r,cv in zip(raw,cp):
   ex=[(u-w*v)/(1-w)for u,w,v in product(r,masses,cv)]
   out.append((min(ex),max(ex)))
  ao=(a[0]*(1-masses[1])/(1-masses[0]), a[1]*(1-masses[0])/(1-masses[1]))
  rp=[r2+x*r1 for r1,r2,x in product(*out,ao)]
  assert out[0][0]>0>out[1][1]
  print(mode,'complete complement actual outside mass',1-masses[1],1-masses[0],'outside individual R',out,'paired outside',min(rp),max(rp))
