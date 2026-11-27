from fractions import Fraction as F

def robust_drifts(D,base_abs,limits,cols):
 (a,b),(c,e)=cols
 return D.add(D.add(D.mul(base_abs[a],limits[b]),D.mul(base_abs[b],limits[a])),
        D.add(D.add(D.mul(base_abs[c],limits[e]),D.mul(base_abs[e],limits[c])),
        D.add(D.mul(limits[a],limits[b]),D.mul(limits[c],limits[e]))))

def weighted(v,s):
 return {k:s*a for k,a in v.items()}

def exact_actions_key(beta,H,J):
 if not isinstance(beta,F) or any(type(x) is not F for x in (*H,*J)):
  raise ValueError('exact action bin cannot be built from interval or binary float')
 return (beta,tuple(H),tuple(J))

def reduce_character_bins(records):
 # input from same exact frame, density prefactors already included.
 # records = ((literal-action-key, exact-character), raw-row dict)
 out={}
 for (law,chi),row in records:
  if any(type(x) is not F for x in row.values()):
   raise ValueError('use proved exact control coefficients; interval sums are separate')
  if len(chi)>4 or len(set(chi))!=len(chi) or tuple(sorted(chi))!=chi:
   raise ValueError('noncanonical character')
  if chi and row.get('z',F(0))!=0:
   raise ValueError('signed partition belongs to the empty character only')
  b=out.setdefault((law,chi),{})
  for k,v in row.items(): b[k]=b.get(k,F(0))+v
 return out

def raw_sum(rows):
 return {k:sum(r[k] for r in rows) for k in rows[0]}

def projective(a,b):
 if a['z']<=0:raise ValueError('base positive partition required')
 mu={k:v/a['z'] for k,v in a.items() if k!='z'}
 zeta=b['z']/a['z']
 if zeta<=-1:raise ValueError('combined partition not positively certified')
 eps={k:(b[k]-mu[k]*b['z'])/a['z'] for k in mu}
 direct={k:v+eps[k]/(1+zeta) for k,v in mu.items()}
 return direct,zeta,eps
