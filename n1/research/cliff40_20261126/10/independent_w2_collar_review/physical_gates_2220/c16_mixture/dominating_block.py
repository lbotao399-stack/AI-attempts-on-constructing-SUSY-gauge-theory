"""Exact same-law signed conditional determinant/terminal curvature gate."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from itertools import product
import json
def q(v):return Q(v)
def I(v):
 if isinstance(v,(tuple,list)):
  a,b=map(q,v);assert a<=b;return a,b
 v=q(v);return v,v
def plus(*A):return sum(x[0] for x in A),sum(x[1] for x in A)
def neg(A):return -A[1],-A[0]
def times(*A):
 x=[__import__('math').prod(z) for z in product(*A)]
 return min(x),max(x)
KEYS=('mass0','s','ss','beta','betas','betass')
def terminal(terms):
 # J hats = actual combined oriented raw terms / common positive block scalar.
 assert set(terms)==set(KEYS)
 z,a,b,l,p,r=[I(terms[k]) for k in KEYS]
 if z[0]<=0:return None
 iz=(1/z[1],1/z[0])
 return plus(neg(times(r,iz)),times(b,l,iz,iz),times(I(2),a,p,iz,iz),
             neg(times(I(2),a,a,l,iz,iz,iz)))
def release(rows,require_margin):
 out=I(0)
 for R in rows:
  assert set(R)=={'gain','dominant','residual'}
  assert set(R['dominant'])==set(R['residual'])==set(KEYS)
  x=terminal({k:plus(I(R['dominant'][k]),I(R['residual'][k])) for k in KEYS})
  if x is None:return {'status':'UNKNOWN_SIGNED_TERMINAL_NORMALIZER'}
  out=plus(out,times(I(R['gain']),x))
 return {'status':'PASS_CONDITIONAL_ARITHMETIC_ONLY' if out[0]>q(require_margin) else 'UNKNOWN_PROJECTED_SLOPE_MARGIN',
  'slope_box':tuple(map(str,out))}
def pin(name,h):
 b=Path(__file__).with_name(name).read_bytes()
 assert sha256(b).hexdigest()==h
 return json.loads(b)
def controls():
 p=pin('projector.json','b2d254a2debe99f842e8e37273095867ffa52e17d458562aff1c5ee2643e9af2')
 s=pin('replay.json','dc36cb4668e897db575911ab051b6159200b059e653d50dfe1eeec19011e4773')
 g=abs(q(p['q_all_center_plus_derivative_per_penalty']))
 good=q(s['results'][1]['rational_outer_beta_1_2'][0]);assert good==Q(309,2000)
 assert s['equal_center_prior_mixture']['strictly_negative'] and g<Q(4,25)
 # With p=posterior bad mass, raw moment errors ≤2p and score moment
 # errors ≤14p; any linked moment derivative error ≤42p.
 P=Q(1,512); B=144*g*P
 assert B<Q(9,200)
 assert good-B>Q(1,10)
 odds=Q(1,81*512)
 assert 3**4*odds==P
 # Arithmetic positives and exact zero normalization and mixture blockers:
 dom=dict(zip(KEYS,(1,0,0,0,0,-1)))
 e=Q(1,32)
 row=dict(gain=1,dominant=dom,residual={k:(-e,e) for k in KEYS})
 assert release([row],Q(1,2))['status'].startswith('PASS')
 bad={**row,'residual':{**row['residual'],'mass0':(-1,0)}}
 assert release([bad],0)['status']=='UNKNOWN_SIGNED_TERMINAL_NORMALIZER'
 bad={**row,'residual':{**row['residual'],'betass':(0,2)}}
 assert release([bad],0)['status']=='UNKNOWN_PROJECTED_SLOPE_MARGIN'
 return dict(threshold_prior_aligned_over_opposed_odds=str(odds),
 proved_posterior_aligned_at_most=str(P),primitive_linked_slope_strict_lower='1/10',
 equal_prior_primitive_is_negative=True,full_physical_jets=None,
 status='exact sufficient dominating-block criterion; full native fixed-output still UNKNOWN')
if __name__=='__main__':print(json.dumps(controls(),indent=2))
