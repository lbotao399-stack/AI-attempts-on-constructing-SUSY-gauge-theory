from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
d=Path(__file__).resolve().parent
outs=[]
a1=d/'verify_allk1.py'
a2=d/'verify_axis2.py'
assert sha256(a1.read_bytes()).hexdigest()=='85412d8ddb9f679331ac264a496d4924fa58a79bb5dcbf86a2b4107babde802d'
for p in (a1,a2):
 s=p.read_text().split('assert max(ans)<')[0]
 env={'__file__':str(p)};exec(compile(s,str(p),'exec'),env);outs.append(env)
a1env,a2env=outs
prev=a1env['prev'];r1=set(a1env['extra']);r2=set(a2env['extra'])
star=a1env['star'];pp=a1env['pp'];bad=a1env['bad']
assert len(prev)==588 and len(r1)==264 and len(r2)==216
full=prev|r1|r2
assert len(full)==1068 and not r1&r2
assert not any(p&star and p&full for p in pp)
assert all(x[a] in (1,4) for x,a in full)
for k in (1,2):
 c={(x,k) for x in a1env['sites'] if x[k] in (1,4)}
 assert len(c)==432 and len(c-full)==4 and c-full<=bad
assert max(a1env['ans'])<F(432,10000) and max(a2env['ans'])<F(4,100)
print('true full two axial classes 428/432 each; 1068 total, residual caps',4*6**4-1280-7-len(full),flush=True)
s=a1.read_text().split('ssrc=d/')[1].split('a=F(88,25)')[0]
en={'__file__':__file__,'d':d,'sha256':sha256,'F':F,'isqrt':isqrt};exec(compile('ssrc=d/'+s,str(a1),'exec'),en)
Q,dn,up,cos_i,exp_int,sq=(en[k] for k in ('Q','dn','up','cos_i','exp_int','sq'))
A=F(117,20);Nphys=F(2592,1295)
Fj=[F(156,1000),F(432,10000),F(4,100)]
assert F(1,5)+2*sum(Fj)+4*Nphys*sum(sq(f) for f in Fj)**2<A
eps=F(1,10**8)
assert 4*6**4-1280-7-len(full)==2829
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
rootA=F(18,5)
assert a1env['ans'][0]<F(13,1000) and a2env['ans'][0]<F(12,1000)
assert __import__('json').loads((d/'c15_forest_588_projection_bound.json').read_text())['cost'][0]<148000
rootF=[F(148,1000),F(13,1000),F(12,1000)]
assert F(1,5)+2*sum(rootF)+4*Nphys*sum(sq(f) for f in rootF)**2<rootA
cr=tail(rootA)
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
hi6=1-(1-(1-cf)**6)/ratio
hi=1-(1-(1-cf)**6*(1-cr))/ratio
rs=[F(140,1000)]+[F(187,1000)]*6
rho=[F(1006,1000)*r+F(1,1000) for r in rs]
nom=F(345,1000)/F(exp_int(up(A*sum(sq(r)+F(286,1000)*r for r in rho)),True),Q)
# Same conditional coupled Wilson moment; optimize t over a predetermined finite grid.
los=[]
for t in [F(i,100) for i in range(30,186)]:
 w=A*(t+F(286,1000)); c=40-2*w
 if c<=8: continue
 base=8*c/(c+8)*(1-F(3)/(2*(c-8)))
 if 5*base<=2*w: continue
 mr=3/(6*base-2*w);ml=F(3)/(c-8)+F(128)/(c-8)**2*mr
 E=7*A/(4*t)+w*(mr+6*ml)
 if E>100: continue
 den=F(exp_int(up(E),True),Q)
 los.append((nom/(den*ratio),t))
lo,t=max(los)
print('1068 genuine overlap common law: leaf floor, lower, upper, t',float(cf),float(cr),float(lo),float(hi6),float(hi),t,flush=True)
assert lo>F(5,10**19) and hi<F(947,1000)
print('PASS genuine complete two-axial original 1068: 5e-19<p<.947')
