from ising_interval import IV
from fractions import Fraction as F
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import contextlib,io,json
from receipt import conditioned,intersect,ORDER,PROJ
p=Path(__file__).parent
pins={'origins.py':'33d0b3ac04287ff2d2e6d8eb42057103a96bbc1c5601315ddadac49df584acb3',
      'temporal.json':'8ed9591919f76af6297ad745a4086c551e584aeba50cfe1d789f0d61baf3d476'}
for f,h in pins.items():assert sha256((p/f).read_bytes()).hexdigest()==h
with contextlib.redirect_stdout(io.StringIO()):import origins as A
D=A.d;pt=D.point
C={t:A.M.moment((0,t)) for t in range(10,15)}
def mul(*v):
 r=pt(1)
 for u in v:r=D.mul(r,u)
 return r
def gp(seq):
 a=0;b=1
 for x in seq:
  b*=(-1)**sum(1 for i in range(4) for j in range(i) if (a>>i)&(x>>j)&1)
  a^=x
 return a,b
frame={'chi':[(0,'E',3,F(1)),(0,'M',6,F(1))],
       'dT':[(t,'E',2,F(t,2)) for t in (-1,1)],
       'dS':[(t,c,k,F(t*l,2)) for t in (-1,1) for c,k,l in [('E',2,-1),('M',7,1)]]}
def table(m):
 a=D.add(pt(1),D.interval(m))
 yy={d:A.y(a,d) for d in range(10,15)}
 matrices={}
 for k,projection in enumerate(PROJ):
  vals={}
  for x in ORDER:
   for z in ORDER:
    vals[x,z]=D.zero
    for i,e,n,h in frame[x]:
     for j,b,w,u in frame[z]:
      if e!=b:continue
      d=12+i-j
      corr=pt(A.card(d)) if e=='E' else D.mul(pt(4),C[d])
      cs=(-1)**(w.bit_count()*(w.bit_count()+1)//2)
      for gg,g in enumerate(yy[d]):
       cc,chi=gp([k,n,gg,w])
       if cc:continue
       vals[x,z]=D.add(vals[x,z],mul(pt(4*h*u*cs*chi),corr,g))
  matrices[projection]=vals
 return matrices
scoped={}
for label,m in [('lo',-A.cap),('hi',A.cap),('zero',F(0)),('tube',(-A.cap,A.cap))]:
 mats=table(m)
 r=conditioned(D,mats,pt(1),True,'native AP full-chi stationary', 'common positive Z removed only in finite fixture')
 for k,x in zip(('c1','c2','tau1','tau2','s1','s2'),A.rp(m)):
  proj='Cgamma0' if k[-1]=='2' else 'C'
  row='chi' if k.startswith('c') else 'dT' if k.startswith('tau') else 'dS'
  z=r['matrices'][proj][('chi',row)]
  assert not (z.lo>x.hi or x.lo>z.hi)
 if label=='zero':
  b=r['matrices']['C']
  for k in [('chi','chi'),('dT','dT')]:assert b[k].lo==0==b[k].hi
  tt=b['chi','dT']; assert tt.lo<=Decimal('0.0533333333333333333333333333333333333333333333333333333333333333333333333')<=tt.hi
  eps=pt(A.rho)
  rho=eps.hi
  interval=lambda z:IV(D.d.subtract(z.lo,rho),D.u.add(z.hi,rho))
  b0,bt,tt=map(interval,(b['chi','chi'],b['dT','dT'],b['chi','dT']))
  det=D.sub(D.mul(b0,bt),D.mul(tt,tt))
  assert det.hi<Decimal('-.00284')
  psd=det.wire()
 scoped[label]=dict(matrices={q:{','.join(k):v.wire() for k,v in vals.items()} for q,vals in r['matrices'].items()},
    normalized_P=r['normalized'][0].wire(),normalized_D=r['normalized'][1].wire())
from ising_interval import IV
# 6 required entries suffice; diagnostics may be absent in real complement data.
ready={z:{k:v for k,v in mat.items() if k in (('chi','chi'),('dT','chi'),('dS','chi'))} for z,mat in table(F(0)).items()}
assert conditioned(D,ready,pt(-1),True,'same law','raw common')['normalized'] is not None
assert conditioned(D,ready,D.interval([-1,1]),True,'same law','raw common')['normalized'] is None
bad=table(F(0));bad['C']['dT','chi']=pt(10)
try:conditioned(D,bad,pt(1),True,'same','raw')
except ValueError as e:assert 'disjoint' in str(e)
else:raise AssertionError('cross-law/source mixture was averaged')
print(json.dumps(dict(scope='true normalized finite stationary selected fixture; common positive raw scale not measured',pins=pins,
  full_matrix_receipts=scoped,psd_counterexample_zero_mass_C_principal_upper=psd[1],
  exact_C_chi_T_minor='-16/5625',needed_original_raw_ward_rows=6,additional_matrix_diagnostic_rows=6,
  no_positive_spectral_gate=True,unsigned_or_unmappable_complement_not_certified=True),indent=2))
