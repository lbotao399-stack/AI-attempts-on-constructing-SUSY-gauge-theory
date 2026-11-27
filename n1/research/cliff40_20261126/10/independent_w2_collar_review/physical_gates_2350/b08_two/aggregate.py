from dataclasses import dataclass
from fractions import Fraction
from ising_interval import IV, Directed

ROWS=('c1','c2','tau1','tau2','s1','s2')
STAGES=('lo','hi','tube')

@dataclass(frozen=True)
class Contract:
 roster: str
 beta_W: Fraction
 probe: str
 chart: tuple
 mass_chart: str  # 'fixed_bare_beta' only
 quantity_unit_scale_id: str

@dataclass(frozen=True)
class Piece:
 key: str
 contract: Contract
 stage: str
 mass: tuple
 outer_scale: IV   # nonnegative geometric/normalization weight, NOT sign
 partition: IV     # signed raw under this scale
 marks: dict       # already signed raw, never multiply by partition

class Gate:
 def __init__(self, D, law):
  self.D=D;self.law=law
  a,b=law.chart
  if type(a) is not Fraction or type(b) is not Fraction or not a<b:
   raise ValueError('bad exact mass chart')
  if law.mass_chart!='fixed_bare_beta' or not isinstance(law.beta_W,Fraction):
   raise ValueError('actual fixed bare coupling required, no physical beta0 equivalence')
 def unscale_input(self,payload,outer_weight,anchor):
  # Relative exp for a caller-declared COMMON positive gauge scale only.
  # Never use a different anchor for each piece; bind it in scale_id.
  d=self.D
  p=payload['scaled_signed_partition']
  if p is None: raise ValueError('missing signed raw partition')
  if payload['representation'] not in ('pf_times_normalized','undivided_cofactors'):
   raise ValueError('normalized mark payload cannot impersonate signed raw')
  g=d.exp(d.sub(d.interval(payload['common_exp_factor_exponent']),d.interval(anchor)))
  w=d.div(d.mul(g,d.interval(outer_weight)),d.interval(payload['full_Haar_group_count']))
  return w,d.interval(p),{r:d.interval(x) for r,x in payload['scaled_weighted_mark_numerators'].items()}
 def combine(self, pieces):
  ds=self.D;a,b=self.law.chart
  stage=pieces[0].stage if pieces else None
  expected={'lo':(a,a),'hi':(b,b),'tube':(a,b)}
  if stage not in expected or len({p.key for p in pieces})!=len(pieces):
   raise ValueError('empty, bad stage, or duplicate disjoint key')
  for p in pieces:
   if p.contract!=self.law or p.stage!=stage or p.mass!=expected[stage]:
    raise ValueError('mixed coupling/source/mass chart/stage')
   if p.outer_scale.lo<0 or set(p.marks)!=set(ROWS):
    raise ValueError('raw-mark roster or positive scale missing')
  z=ds.sum(ds.mul(p.outer_scale,p.partition) for p in pieces)
  y={k:ds.sum(ds.mul(p.outer_scale,p.marks[k]) for p in pieces) for k in ROWS}
  a,b,c,e,f,g=(y[k] for k in ROWS)
  n=ds.sub(ds.mul(g,c),ds.mul(f,e))
  den=ds.sub(ds.mul(a,e),ds.mul(b,c))
  if z.contains_zero():
   return dict(z=z,raw=y,P_raw=n,D_raw=den,P=None,D=None,fail='SIGNED_PARTITION_UNRESOLVED')
  z2=ds.mul(z,z)
  return dict(z=z,raw=y,P_raw=n,D_raw=den,P=ds.div(n,z2),D=ds.div(den,z2),fail=None)
 def certify(self,by_stage,D_floor,orientation=(1,-1),require_positive_Z=True):
  if set(by_stage)!=set(STAGES) or orientation not in ((1,-1),(-1,1)):
   raise ValueError('need bracket endpoints and connected tube')
  keys=[{p.key for p in by_stage[s]} for s in STAGES]
  if len(keys[0])==0 or not all(keys[0]==x for x in keys):
   raise ValueError('the same disjoint pieces required at both endpoints and entire mass interval')
  for stage,seq in by_stage.items():
   if any(z.stage!=stage for z in seq): raise ValueError('stage label misbound')
  r={s:self.combine(by_stage[s]) for s in STAGES}
  tube_by_key={p.key:p for p in by_stage['tube']}
  for stage in ('lo','hi'):
   for p in by_stage[stage]:
    t=tube_by_key[p.key]
    pair=[(p.outer_scale,t.outer_scale),(p.partition,t.partition)]+[(p.marks[k],t.marks[k]) for k in ROWS]
    if any(x.lo>y.hi or y.lo>x.hi for x,y in pair):
     raise ValueError('tube contradicts separately certified endpoint input')
  failures=[]
  if any(r[s]['fail'] or (require_positive_Z and r[s]['z'].lo<=0) for s in STAGES):
   failures.append('SIGNED_PARTITION')
  for sx,sign in zip(('lo','hi'),orientation):
   p=r[sx]['P']
   if p is None or not (p.lo>0 if sign>0 else p.hi<0):
    failures.append('ENDPOINT_'+sx.upper())
  floor=self.D.interval(D_floor)
  if floor.lo<=0:raise ValueError('strict positive denominator floor needed')
  dt=r['tube']['D']
  if dt is None or dt.hi>=-floor.hi:
   failures.append('CONNECTED_D_TUBE')
  return r,failures
