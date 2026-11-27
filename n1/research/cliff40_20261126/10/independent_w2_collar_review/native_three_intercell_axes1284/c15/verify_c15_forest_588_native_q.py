from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import factorial, isqrt
import json,sys
p=Path(__file__).resolve().parent
D=json.loads((p/'c15_forest_588_projection_bound.json').read_text())
block=p/'verify_c15_forest_588_blocks.py'
s=block.read_bytes()
assert sha256(s).hexdigest()==(p/'blocks_sha.txt').read_text().strip()
if '--arithmetic-only' not in sys.argv:
 en={'__file__':str(block)}
 exec(compile(s,str(block),'exec'),en)
 def verify(a,b):
  if isinstance(b,dict): return set(a)==set(b) and all(verify(a[k],v) for k,v in b.items())
  if isinstance(b,list): return len(a)==len(b) and all(verify(x,y) for x,y in zip(a,b))
  return type(b) is int and a<=b
 assert verify(en['cert'],D)
 gap=p/'verify_native_intercell_gap.py'
 assert sha256(gap.read_bytes()).hexdigest()=='c420a72a5010abfbb17157a87787f71c74ff7e8355a9b6510075c10f741ffe0c'
 exec(compile(gap.read_bytes(),str(gap),'exec'),{'__file__':str(gap)})
rad=p/'radial540.py'
assert sha256(rad.read_bytes()).hexdigest()=='4facbc13771fc831299bfe6a8fb44ad1bf1c1ee0f2e42a603223401fe8cd5b7b'
en={'__file__':str(rad)};exec(compile(rad.read_bytes(),str(rad),'exec'),en)
Q=10**18; dn,up,cos_i,exp_int=(en[k] for k in ('dn','up','cos_i','exp_int'))
assert en['STEP']==400
def sq(x):return F(1+isqrt((x*10**16).__floor__()),10**8)
a=F(177,100)
g=F(2592,1295)
H=1+2*g
cost=[F(x,10**6) for x in D['cost']]
assert cost[0]<F(156,1000) and cost[1]<F(156,1000)
assert F(2,10)+2*F(156,1000)*H<a
eps=F(1,10**8)
assert 4*6**4-1280-7-588==3309
assert (F(255,1000)-F(255,1000)**3/6)>F(1,4)+5*eps
# Native full-L conditional two-sided scalar leaf tail via exact latitude integrals.
N,Z=0,0
for j in range(280):
 cl,ch=F(cos_i(j+1)[0],Q),F(cos_i(j)[1],Q)
 assert 0<cl<ch<=1
 ll,hh=F(j,400),F(j+1,400)
 if j<102:
  val=exp_int(up(48*(ch-1)+a*hh),True)
  Z+=up(ch*ch*F(val,Q))
 else:
  val=exp_int(dn(48*(cl-1)-a*hh),False)
  N+=dn(cl*cl*F(val,Q))
cf=F(N,N+Z)
assert cf>F(354,10000),float(cf)
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
assert ratio<F(104,100)
# Lower winding mass: direct native temporal derivative integrates at fixed arbitrary S.
rs=[F(140,1000)]+[F(187,1000)]*6
rho=[F(1006,1000)*r+F(1,1000) for r in rs]
nom=F(345,1000)/F(exp_int(up(a*sum(sq(r)+F(286,1000)*r for r in rho)),True),Q)
# Full denominator upper relative same positive W_S L(T,S). True W_7 MGF bounds.
t=F(16,10); w=a*(t+F(286,1000));c=40-2*w
base=8*c/(c+8)*(1-F(3)/(2*(c-8)))
assert 5*base>2*w
mr=3/(6*base-2*w)
ml=F(3)/(c-8)+F(128)/(c-8)**2*mr
den=F(exp_int(up(7*a/(4*t)+w*(mr+6*ml)),True),Q)
lo=nom/(den*ratio)
hi=1-cf/ratio
print('native latitude tail, strict ratio comparison and probability interval',float(cf),float(ratio),float(lo),float(hi),flush=True)
assert lo>F(4,10**6) and hi<F(966,1000)
print('PASS 588 original fully unrestricted disjoint spatial links: .000004<p<.966')
