from ising_interval import IV

ORDER=('chi','dT','dS')
PROJ=('C','Cgamma0')
REQUIRED=(('chi','chi'),('dT','chi'),('dS','chi'))

def intersect(a,b):
 lo=max(a.lo,b.lo);hi=min(a.hi,b.hi)
 if lo>hi:raise ValueError('disjoint same-law source-order enclosures')
 return IV(lo,hi)

def conditioned(D,collection,ZZ,swap_authority,deck='',unit=''):
 if not (deck and unit and set(collection)==set(PROJ) and swap_authority):
  raise ValueError('requires common raw deck/units and proved stationary R swap')
 Z=D.interval(ZZ)
 result={}
 for q,block in collection.items():
  data={}
  for pair,value in block.items():
   if len(pair)!=2 or any(a not in ORDER for a in pair):
    raise ValueError('only original matrix rows')
   a,b=pair;key=tuple(sorted((a,b),key=ORDER.index))
   if key in data:data[key]=intersect(data[key],D.interval(value))
   else:data[key]=D.interval(value)
  if any(tuple(sorted(k,key=ORDER.index)) not in data for k in REQUIRED):
   raise ValueError('missing original chi-column entries')
  result[q]=data
 def get(q,a,b): return result[q][tuple(sorted((a,b),key=ORDER.index))]
 c1,t1,s1=(get('C',r,'chi') for r in ORDER)
 c2,t2,s2=(get('Cgamma0',r,'chi') for r in ORDER)
 pr=D.sub(D.mul(s2,t1),D.mul(s1,t2))
 dr=D.sub(D.mul(c1,t2),D.mul(c2,t1))
 if Z.contains_zero(): norm=None
 else:
  z2=D.mul(Z,Z);norm=[D.div(pr,z2),D.div(dr,z2)]
 return dict(partition=Z,matrices=result,raw_P=pr,raw_D=dr,normalized=norm)
