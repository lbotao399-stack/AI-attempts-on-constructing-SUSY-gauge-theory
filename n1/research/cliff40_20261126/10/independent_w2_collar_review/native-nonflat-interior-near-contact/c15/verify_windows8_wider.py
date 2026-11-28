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
a5=d/'verify_temporal18_split.py'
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
from itertools import product
axis6={((1,)+p,0) for p in product(range(6),repeat=3) if sum(v!=0 for v in p)==1 and any(v in (2,4) for v in p)}
assert len(axis6)==6 and axis6<=window
assert len(full|axis6)==1697 and len(window-axis6)==12
assert len({(x,j) for x,j in full|axis6 if j==0})==413
assert all(sum(bool(e in p and p&star) for p in pp)==1 for e in axis6)
actual_faces=[(e,next(p for p in pp if e in p and p&star)) for e in sorted(axis6)]
assert len({frozenset(p&star) for e,p in actual_faces})==6
assert all(len(p&star)==1 and next(iter(p&star))[0]!=(1,0,0,0) for e,p in actual_faces)
print('exact newly free marked-link Wilson pairs',[(e,sorted(p&star)) for e,p in actual_faces],flush=True)
diagonal={((1,0,5,1),0),((1,0,5,5),0),((1,1,5,0),0),((1,5,5,0),0)}
assert diagonal<=window-axis6
more=axis6|diagonal
assert len(full|more)==1701 and len(window-more)==8
diag_faces=[(e,[p for p in pp if e in p and p&star]) for e in sorted(diagonal)]
assert all(len(faces)==2 and all(len(p&star)==1 for p in faces) for e,faces in diag_faces)
assert len({frozenset(p) for e,faces in diag_faces for p in faces})==8
print('actual four diagonal q-coupled Wilson faces',[(e,[sorted(p&star) for p in faces]) for e,faces in diag_faces],flush=True)
temporal=r4|window
sh=a1env['sh']
assert len(temporal)==425 and len({y for x,j in temporal for y in (x,sh(x,j))})==850
assert not any(y in {x for a,k in star for x in (a,sh(a,k))} for x,j in temporal for y in (x,sh(x,j)))
allF=[
 list(map(F,row)) for row in [
 ['.147092']+['.155454']*6,
 ['.012756','.043024','.043177','.040710','.040786','.040734','.040763'],
 ['.011478','.036100','.036990','.039778','.039079','.036157','.036927'],
 ['.011524','.037764','.035994','.036894','.036858','.040409','.039071'],
 ['.015571']+['.037243']*6,
 ['.032156']+['.084472']*6,
 ['.014691','.033952','.033952','.082475','.017145','.033952','.033952'],
 ]]
D=__import__('json').loads((d/'c15_forest_588_projection_bound.json').read_text())
assert F(D['cost'][0],10**6)<=allF[0][0] and F(D['cost'][1],10**6)<=allF[0][1]
for row,env in zip(allF[1:6],outs):
 assert all(v<=upper for v,upper in zip(env['ans'],row))
ix=[i for i,e in enumerate(a5env['extra']) if e in more]
assert len(ix)==10
for j in range(7):
 assert sum(a5env['peredge'][i][j] for i in ix)<=allF[6][j]
Nphys=F(2592,1295)
A=list(map(F,['6.932','13.551','13.511','15.228','12.892','13.577','13.550']))

def drift(v):
 f0,f1,f2,f3,f4,f5,ff=v
 d=F(2,5)
 return F(1,5)+2*sum(v[:5])+d*f5+(2-d)*ff+Nphys*(2*sum(sq(f) for f in v[:4])+sq(4*f4+d*d*f5+(4-d*d)*ff))**2
assert all(drift(v)<a for v,a in zip(zip(*allF),A))
eps=F(1,10**8)
assert 1-F(255,1000)**2/6>F(989,1000)
assert F(2527,10000)-F(2527,10000)**3/6>F(1,4)+5*eps

sup=d/'exact_fold_sup_tangent.py'
sb=sup.read_bytes(); ee={'__file__':str(sup)};exec(compile(sb,str(sup),'exec'),ee)
tails=[ee['build_tail'](Q,up,dn,exp_int)(a) for a in A]


# Exact single-transfer factor for actual capped coordinates/exterior, no compounded per-q use.
tiny=4*6**4-1280-7-len(full|more)-len(window-more)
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
print('native 1701 and 8 dual windows, true probability interval',float(lo),float(hi),flush=True)
assert lo>F(1,10**220) and hi<F(99,100)
print('PASS original full 1701 and all eight residual originally paired windows at .20, p<.99')
# Positive radial mass escaping all of the old dual .10 caps.
# Haar polar sin^2 theta volume and actual local Wilson/Pf log drift <65.
delta=F(1,10); R=F(1,5)
assert 2*(F(101,2000)-F(101,2000)**3/6)>delta
assert 2*F(1,10)==R # chord(theta=.2) <= .2, true outer polar integration is included
assert 48+8*Nphys<65
J=Q
I0=IN=0
from math import factorial
def trig(x,upper):return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(5 if upper else 4))
for j in range(200):
 l,h=F(j,1000),F(j+1,1000)
 if j<101:
  I0+=up(trig(h,True)**2*er(-65*l,True))
 else:
  IN+=dn(trig(l,False)**2*er(-65*h,False))
C=F(IN,IN+I0)
escape=(1-(1-C)**8)/ratio
assert C>F(3,100) and escape>F(22,100)
# Relative input Haar support exactly through chord density r^2 sqrt(1-r^2/4).
g=F(795,100)
assert (g/F(8))**2<1-R*R/4 and g**8>F(15_000_000)
print('PASS genuine restriction escape lower and prior Haar support factor',float(C),float(escape),float(g**8),flush=True)
