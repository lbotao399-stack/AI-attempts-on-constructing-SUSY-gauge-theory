from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
d=Path(__file__).resolve().parent
outs=[]
a1=d/'verify_allk1.py'
a2=d/'verify_axis2.py'
a3=d/'verify_axis3.py'
a4=d/'verify_temporal425.py'
a5=d/'verify_temporal18_split.py'
assert sha256(a1.read_bytes()).hexdigest()=='85412d8ddb9f679331ac264a496d4924fa58a79bb5dcbf86a2b4107babde802d'
assert sha256(a2.read_bytes()).hexdigest()=='d26d9ad304962e7753a1f50d36bd74a285e74ce9d6e8c86fc48bd5f5c49de5b0'

assert sha256(a3.read_bytes()).hexdigest()=='94eaa86e5d2c6fa8fab6971a6f0b164a3814f77e44f93482e48bbdddbb9e489a'
for p in (a1,a2,a3,a4):
 s=p.read_text().split('assert max(ans)<')[0]
 env={'__file__':str(p)};exec(compile(s,str(p),'exec'),env);outs.append(env)
a1env,a2env,a3env,a4env=outs
prev=a1env['prev'];r1=set(a1env['extra']);r2=set(a2env['extra'])
r3=set(a3env['extra'])
r4=set(a4env['extra'])

star=a1env['star'];pp=a1env['pp'];bad=a1env['bad']
assert len(prev)==588 and len(r1)==264 and len(r2)==len(r3)==216
full=prev|r1|r2|r3|r4
assert len(full)==1709 and all(not r4&r for r in (prev,r1,r2,r3)) and not r1&r2 and not r2&r3 and not r1&r3
assert sum(x[0]==4 for x,j in r4)==216 and sum(x[0]==1 for x,j in r4)==209
assert not any(p&star and p&(full-r4) for p in pp)

assert all(x[a] in (1,4) for x,a in full)
for k in (1,2,3):
 c={(x,k) for x in a1env['sites'] if x[k] in (1,4)}
 assert len(c)==432 and len(c-full)==4 and c-full<=bad
assert r4=={(x,0) for x in a1env['sites'] if x[0] in (1,4)}-star
assert len(r4)==425 and all(not (p&star and p&(full-r4)) for p in pp)
assert sum(bool(p&star and p&r4) for p in pp)==30
print('complete original temporal intercell class (425 exterior + 7 q); 1709 full exterior, 2188 residual caps',flush=True)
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

assert max(a1env['ans'])<F('.0432') and a1env['ans'][0]<F('.013')
assert max(a2env['ans'])<F('.040') and a2env['ans'][0]<F('.012')
assert max(a3env['ans'])<F('.041') and a3env['ans'][0]<F('.012')
assert max(a4env['ans'])<F('.12172') and a4env['ans'][0]<F('.04773')
Nphys=F(2592,1295)
A=[F('7.7')]+[F('15.8')]*6
roots=list(map(F,['.148','.013','.012','.012','.04773']))
leaves=list(map(F,['.156','.0432','.040','.041','.12172']))
def drift(v):return F(1,5)+2*sum(v)+4*Nphys*sum(sq(x) for x in v)**2
assert drift(roots)<A[0] and drift(leaves)<A[1]
eps=F(1,10**8)
assert 1-F(255,1000)**2/6>F(989,1000)
assert F(2527,10000)-F(2527,10000)**3/6>F(1,4)+5*eps

sup=d/'exact_fold_inner_ref.py'
sb=sup.read_bytes(); ee={'__file__':str(sup)};exec(compile(sb,str(sup),'exec'),ee)
tails=[ee['build_tail'](Q,up,dn,exp_int)(a) for a in A]


# Exact single-transfer factor for actual capped coordinates/exterior, no compounded per-q use.
tiny=4*6**4-1280-7-len(full)
assert tiny==2188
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
print('native 1709 all temporal exterior free, true probability interval',float(lo),float(hi),flush=True)
assert lo>F(1,10**230) and hi<F(98,100)
print('PASS original full 1709 and all 432 total true temporal intercell links, p<.98')
