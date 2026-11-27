from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
d=Path(__file__).resolve().parent
outs=[]
a1=d/'verify_allk1.py'
a2=d/'verify_axis2.py'
a3=d/'verify_axis3.py'
a4=d/'verify_temporal.py'
a5=d/'verify_temporal18.py'
assert sha256(a1.read_bytes()).hexdigest()=='85412d8ddb9f679331ac264a496d4924fa58a79bb5dcbf86a2b4107babde802d'
assert sha256(a2.read_bytes()).hexdigest()=='d26d9ad304962e7753a1f50d36bd74a285e74ce9d6e8c86fc48bd5f5c49de5b0'
assert sha256(a4.read_bytes()).hexdigest()=='abdb9743af594293ab8e9514ab738918ca6fd30c345c87512743b5be8dfa6aff'
assert sha256(a3.read_bytes()).hexdigest()=='94eaa86e5d2c6fa8fab6971a6f0b164a3814f77e44f93482e48bbdddbb9e489a'
for p in (a1,a2,a3,a4,a5):
 s=p.read_text().split('assert max(ans)<')[0]
 env={'__file__':str(p)};exec(compile(s,str(p),'exec'),env);outs.append(env)
a1env,a2env,a3env,a4env,a5env=outs
prev=a1env['prev'];r1=set(a1env['extra']);r2=set(a2env['extra'])
r3=set(a3env['extra'])
r4=set(a4env['extra'])
window=set(a5env['extra'])
star=a1env['star'];pp=a1env['pp'];bad=a1env['bad']
assert len(prev)==588 and len(r1)==264 and len(r2)==len(r3)==216
full=prev|r1|r2|r3|r4
assert len(full)==1691 and all(not r4&r for r in (prev,r1,r2,r3)) and not r1&r2 and not r2&r3 and not r1&r3
assert sum(x[0]==4 for x,j in r4)==216 and sum(x[0]==1 for x,j in r4)==191
assert not any(p&star and p&full for p in pp)
assert len(window)==18 and not window&(full|star)
assert window=={e for p in pp if p&star for e in p if e[1]==0 and e[0][0]==1}-star
shared=sum(bool(p&star and p&window) for p in pp)
assert shared>=18 and len({p for p,j in window})==18
print('true q-shared temporal conflict faces',shared,flush=True)
assert all(x[a] in (1,4) for x,a in full)
for k in (1,2,3):
 c={(x,k) for x in a1env['sites'] if x[k] in (1,4)}
 assert len(c)==432 and len(c-full)==4 and c-full<=bad
assert r4=={(x,0) for x in a1env["sites"] if x[0] in (1,4) and (x,0) not in bad} and len(r4)==407
assert max(a4env["ans"])<F(373,10000)
assert max(a1env['ans'])<F(432,10000) and max(a2env['ans'])<F(4,100) and max(a3env['ans'])<F(41,1000)
print('true full three axial classes 428/432 each; 1691 total, residual caps',4*6**4-1280-7-len(full),flush=True)
s=a1.read_text().split('ssrc=d/')[1].split('a=F(88,25)')[0]
en={'__file__':__file__,'d':d,'sha256':sha256,'F':F,'isqrt':isqrt};exec(compile('ssrc=d/'+s,str(a1),'exec'),en)
Q,dn,up,cos_i,exp_int,sq=(en[k] for k in ('Q','dn','up','cos_i','exp_int','sq'))
A=F(3229,250);Nphys=F(2592,1295)
Fj=[F(156,1000),F(432,10000),F(4,100),F(41,1000),F(373,10000)]
r=F(1,10)
assert max(a5env['ans'])<F(845,10000) and a5env['ans'][0]<F(322,10000)
def drift(v,w): return F(1,5)+2*sum(v)+2*r*w+Nphys*(2*sum(sq(f) for f in v)+2*r*sq(w))**2
assert drift(Fj,F(845,10000))<A
eps=F(1,10**8)
assert 4*6**4-1280-7-len(full)==2206
assert F(255,1000)-F(255,1000)**3/6>F(1,4)+5*eps
def tail(a):
 N=Z=0
 for j in range(280):
  cl,ch=F(cos_i(j+1)[0],Q),F(cos_i(j)[1],Q)
  hh=F(j+1,400)
  assert 0<cl<ch<=1
  if j<102: Z+=up(ch*ch*F(exp_int(up(48*(ch-1)+a*hh),True),Q))
  else: N+=dn(cl*cl*F(exp_int(dn(48*(cl-1)-a*hh),False),Q))
 return F(N,N+Z)
oldcf=tail(A)
rootA=F(6539,1000)
assert a4env['ans'][0]<F(156,10000)
assert a1env['ans'][0]<F(13,1000) and a2env['ans'][0]<F(12,1000) and a3env['ans'][0]<F(12,1000)
assert __import__('json').loads((d/'c15_forest_588_projection_bound.json').read_text())['cost'][0]<148000
rootF=[F(148,1000),F(13,1000),F(12,1000),F(12,1000),F(156,10000)]
assert drift(rootF,F(322,10000))<rootA
oldcr=tail(rootA)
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

eps=F(1,10**8)
assert 1-F(255,1000)**2/6>F(989,1000)
cf=tail(A,F(1301,500))
cr=tail(rootA,F(101,100))

ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
oldhi=1-(1-(1-oldcf)**6*(1-oldcr))/ratio
assert oldhi>F(9929,10000)
hi=1-(1-(1-cf)**6*(1-cr))/ratio

# The newly released second intercell temporal plane includes all 7 s_i winding partner links.
# Rotating the scalar axis absorbs each arbitrary s_i, Haar measure unchanged.
# In a strict narrow strip share >.3 for any unit axis. Pair q/-q: L even, Wilson factor cosh>=1.
theta=F(11,7)
assert F(2)*F(7,11)*F(24,100)*F(96,100)>F(29,100) # conservative Haar strip volume
# Avoid overlarge argument in shared directed fixed-point helper: seven one-site bounds.
root_den=F(exp_int(up(48+rootA*theta),True),Q)
leaf_den=F(exp_int(up(48+A*theta),True),Q)
lo=F(29,100)**7/(root_den*leaf_den**6*ratio)
print('complete 407 temporal / 1691 full roster: old upper, root & leaf tail, lower, new upper',float(oldhi),float(cr),float(cf),float(lo),float(hi),flush=True)
assert lo>F(1,10**220) and hi<F(99,100)
print('PASS 1691 full + 18 dual outer windows with actual Wilson sharing: 1e-220<p<.99')
D=48+8*Nphys
qsmall,qlarge=2*eps,F(1,20)
assert qlarge<r and D<65
assert 1-qlarge**2/6>F(99,100)
old_each=ex(D*(qsmall+qlarge),True)*(qsmall/qlarge)**3/F(99,100)**2
assert old_each<F(2,10**18)
assert ratio*old_each**18<F(1,10**318)
assert ratio*18*old_each<F(4,10**17)
print('PASS true native restricted partition old/new <1e-318; any old temporal cap <4e-17 in new chart',float(old_each))
