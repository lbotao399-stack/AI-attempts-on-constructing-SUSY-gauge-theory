from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
d=Path(__file__).resolve().parent
outs=[]
a1=d/'verify_allk1.py'
assert sha256(a1.read_bytes()).hexdigest()=='85412d8ddb9f679331ac264a496d4924fa58a79bb5dcbf86a2b4107babde802d'
for i in range(4):
 p=d/f'verify_axis_full_projector_{i}.py'
 env={'__file__':str(p)}
 exec(compile(p.read_bytes(),str(p),'exec'),env);outs.append(env)
groups=[set(env['extra']) for env in outs]
star=outs[0]['star'];pp=outs[0]['pp'];bad=outs[0]['bad'];sites=outs[0]['sites']
for i,es in enumerate(groups):
 assert es=={(x,i) for x in sites if x[i] in (1,4)}
 assert len(es)==432
intercell=set.union(*groups)
assert len(intercell)==1728 and star<=intercell
full=intercell-star
conflict=(intercell&bad)-groups[0]
assert len(star)==7 and len(full)==1721 and len(conflict)==12
assert [len(es&conflict) for es in groups]==[0,4,4,4]
faces=[p for p in pp if p&star and p&conflict]
assert len(faces)==6 and all(len(p&conflict)==2 and len(p&star)==1 for p in faces)
print('all 1728 original intercell links now unrestricted: 1721 exterior plus 7 true winding q; spatial q-conflicts cleared',len(conflict),len(faces),flush=True)
s=a1.read_text().split('ssrc=d/')[1].split('a=F(88,25)')[0]
en={'__file__':__file__,'d':d,'sha256':sha256,'F':F,'isqrt':isqrt};exec(compile('ssrc=d/'+s,str(a1),'exec'),en)
Q,dn,up,cos_i,exp_int,sq=(en[k] for k in ('Q','dn','up','cos_i','exp_int','sq'))

from functools import lru_cache
@lru_cache(None)
def ex(x, upper):return F(exp_int((up if upper else dn)(x),upper),Q)
# M lower ratio on each outer band, from logcosh convexity comparison.
def tail(a,K):
 t=F(255,1000)
 assert (ex(a*t,True)+ex(-a*t,True))/2<ex(K,False)
 R=F(0)
 for aa,bb in [(102,120),(120,140),(140,160),(160,200),(200,280)]:
  v=F(bb,400)
  b=K*F(989,1000)/v
  Z=F(0);N=F(0)
  for j in range(102):
   ch=F(cos_i(j)[1],Q); l,h=F(j,400),F(j+1,400)
   Z+=ch*ch*ex(48*(ch-1)-a*l-b*l,True)
  for j in range(aa,bb):
   cl=F(cos_i(j+1)[0],Q); h=F(j+1,400)
   N+=cl*cl*ex(48*(cl-1)-a*h-K,False)
  R+=N/Z
 return R/(1+R)

from math import prod


Nphys=F(2592,1295)
A=[F('12.1')]+[F('16.02')]*6
roots=list(map(F,['.147612','.070420','.070420','.070420']))
assert all(env['ans'][0]<f for env,f in zip(outs,roots))
def drift(v):return F(1,5)+2*sum(v)+4*Nphys*sum(sq(x) for x in v)**2
assert drift(roots)<A[0]
assert 8*Nphys<A[1] # genuine half-Pf native derivative rank 8, norm 2
eps=F(1,10**8)
assert 1-F(255,1000)**2/6>F(989,1000)
assert F(2527,10000)-F(2527,10000)**3/6>F(1,4)+5*eps

sup=d/'exact_fold_inner_ref.py'
sb=sup.read_bytes(); ee={'__file__':str(sup)};exec(compile(sb,str(sup),'exec'),ee)
tails=[ee['build_tail'](Q,up,dn,exp_int)(a) for a in A]


# Exact single-transfer factor for actual capped coordinates/exterior, no compounded per-q use.
tiny=4*6**4-1280-7-len(full)
assert tiny==2176
pf_cap=7776*32*eps/(F(1295,2592)-32*eps)
w_cap=48*tiny*eps
mark_cap=4*F(7,10)*F(1,10**5) # actual 4 observed outputs; log2<.7
assert pf_cap<F(5,1000) and w_cap<F(11,10000)
def er(x,hi):return F(exp_int((up if hi else dn)(x),hi),Q)
assert er(F(7,10),False)>2
ratio=F(1278,1265)*er(2*(pf_cap+w_cap+mark_cap),True)
assert ratio<F(1023,1000)
print('true common density-transfer factor',float(ratio),flush=True)

hi=1-(1-prod(1-c for c in tails))/ratio
lo=F(29,100)**7/(prod(ex(48+a*F(11,7),True) for a in A)*ratio)
assert F(2)*F(7,11)*F(24,100)*F(96,100)>F(29,100)
print('directed tails',list(map(float,tails)),flush=True)
print('native 1721 all temporal and spatial intercell exterior free, true probability interval',float(lo),float(hi),flush=True)
assert lo>F(1,10**235) and hi<F(986,1000)
print('PASS 1721 exterior + seven q; 1728 actual original intercell, p<.986')
