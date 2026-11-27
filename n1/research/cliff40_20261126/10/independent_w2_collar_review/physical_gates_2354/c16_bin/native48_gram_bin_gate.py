from fractions import Fraction as Q
from native48_rational_gram_api import compute,plus,neg,times,box,rational
from functools import reduce
import json
def sum_box(v):return reduce(plus,v,(Q(0),Q(0)))
def scale(x,y):return times(x,(y,y))
def sub(x,y):return plus(x,neg(y))
def bounds(b):
 b=tuple(map(rational,b))
 if len(b)!=2 or b[1]<b[0]:raise ValueError('invalid box')
 return b
def gate(rows,c):
 # Each row: fixed exhaustive Gram bin, exact mass, mass-derivative
 # interval, f and f_k conditional mean boxes, within-bin certified data.
 if not rows or sum(rational(z['p']) for z in rows)!=1:
  raise ValueError('need exhaustive exact probability masses')
 c=rational(c)
 if not (lambda x:x[0]<=0<=x[1])(sum_box(bounds(z['dp']) for z in rows)):
  raise ValueError('normalized mass derivatives are incompatible')
 direct=[];between=[];rad=Q()
 for z in rows:
  p=rational(z['p']);f=bounds(z['f']);fk=bounds(z['fk'])
  dp=bounds(z['dp']);b=[]
  if p<=0:raise ValueError('unverified zero mass; remove only with proof')
  for l,r in (('osc_f','half_tv'),('sd_f','sd_score')):
   if {l,r}<=z.keys():
    v,w=rational(z[l]),rational(z[r])
    if min(v,w)<0:raise ValueError('negative residual premise')
    b.append(v*w)
  if not b or min(b)<0:raise ValueError('need nonnegative within-bin directional bound')
  direct.append(scale(fk,p))
  between.append(times(sub(f,(c,c)),dp))
  rad+=p*min(b)
 total=plus(plus(sum_box(direct),sum_box(between)),box(0,rad))
 return dict(direct=sum_box(direct),between=sum_box(between),within=box(0,rad),
             total=total,sign='positive' if total[0]>0 else 'negative' if total[1]<0 else 'unknown')
def test():
 z=[0]*4;A=[[7,0,0,0],z,z]
 h=[compute(1,A,[[s,0,0,0],[0,s,0,0],[-s,0,0,0]],-1) for s in (7,-7)]
 def config(g):
  r=[plus(x['Yk'],(G,G)) for G,x in zip(g,h)]
  dp=scale(sub(*r),Q(1,4))
  return [dict(p='1/2',dp=dp if j==0 else neg(dp),f=x['Yss'],fk=x['Yssk'],
               osc_f=0,half_tv=0,sd_f=0,sd_score=0) for j,x in enumerate(h)]
 p,n=[gate(config(g),0) for g in ((1,-1),(-1,1))]
 assert p['sign']=='positive' and n['sign']=='negative'
 # Offset by 10^6 in G; centered score and output interval must be identical.
 assert p==gate(config((1000001,999999)),0)
 u=config((1,-1));u[0]['osc_f']=u[1]['osc_f']=1;u[0]['half_tv']=u[1]['half_tv']=1
 u[0].pop('sd_f');u[1].pop('sd_f')
 uncertain=gate(u,0)
 assert uncertain['sign']=='unknown'
 def fmt(m):return{k:([float(a) for a in v] if type(v)==tuple else v) for k,v in m.items()}
 return dict(aligned_high_centered_transfer=fmt(p),aligned_low_centered_transfer=fmt(n),
             broad_residual=fmt(uncertain),same_f_and_G_marginals=True,constant_shift_invariant=True,
             hypothetical_same_law_export_values_not_native_measure=True)
if __name__=='__main__':print(json.dumps(test(),indent=2))
