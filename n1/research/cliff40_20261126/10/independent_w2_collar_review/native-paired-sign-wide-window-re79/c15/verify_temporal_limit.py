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
assert len(full)==1691 and not r1&r2 and not r2&r3 and not r1&r3
assert not any(p&star and p&full for p in pp)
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
A=F(25,2);Nphys=F(2592,1295)
Fj=[F(156,1000),F(432,10000),F(4,100),F(41,1000),F(373,10000)]
assert F(1,5)+2*sum(Fj)+4*Nphys*sum(sq(f) for f in Fj)**2<A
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
cf=tail(A)
rootA=F(32,5)
assert a4env['ans'][0]<F(156,10000)
assert a1env['ans'][0]<F(13,1000) and a2env['ans'][0]<F(12,1000) and a3env['ans'][0]<F(12,1000)
assert __import__('json').loads((d/'c15_forest_588_projection_bound.json').read_text())['cost'][0]<148000
rootF=[F(148,1000),F(13,1000),F(12,1000),F(12,1000),F(156,10000)]
assert F(1,5)+2*sum(rootF)+4*Nphys*sum(sq(f) for f in rootF)**2<rootA
cr=tail(rootA)
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
hi6=1-(1-(1-cf)**6)/ratio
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
print('strict whole t=4 plane plus 3 spatial axes: root & leaf tail, lower, upper',float(cr),float(cf),float(lo),float(hi),flush=True)
assert lo>0 and hi>F(99,100)
print('FAIL OF SUFFICIENT CERTIFICATE ONLY: opposite-plane + all compatible t=1 exceeds .99; does not falsify actual probability')
