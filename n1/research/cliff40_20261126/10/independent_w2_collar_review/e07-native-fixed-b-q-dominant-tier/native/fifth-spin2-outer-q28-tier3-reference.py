"""Actual reference q tilted mass, distinguished from finite rule weight."""
from fractions import Fraction as F
from pathlib import Path
from mpmath import iv
import json
iv.dps=65
def z(x):
 x=F(x);return iv.mpf(x.numerator)/x.denominator
j=json.loads(Path('fifth-spin2-outer-q28.json').read_text());t2=F(j['q_axis_norm_sq']);t=iv.sqrt(z(t2))
v=z(1);Z=v
for n in range(1,145):
 v*=z(t2/4)/(n*(n+1));Z+=v
Z+=iv.mpf([0,1])*v*z(t2/4)/(145*146)/(1-z(t2/4)/(146*147))
def band(lo,hi,n):
 lo,hi=F(lo),F(hi);step=(hi-lo)/n
 l=z(0);u=z(0)
 for k in range(n):
  a=lo+k*step;b=a+step
  l+=(iv.exp(t*z(a))*iv.sqrt(z(1-b*b))).a
  u+=(iv.exp(t*z(b))*iv.sqrt(z(1-a*a))).b
 q=z(2*step)/iv.pi/Z
 return [float((l*q).a),float((u*q).b)]
def ivq(x):
 lo,hi=map(F,x);return z(lo)+iv.mpf([0,1])*z(hi-lo)
g0=j['groups'][3]['rows'][0]
q0,_,qp,_=map(ivq,g0['q_exact'])
b0=F(j['b0']);folded_x=(z(F(24)+40*b0)*q0+z(F(8000,641))*qp)/t
assert folded_x.a>z(F(49,50))
print(json.dumps(dict(status='Q_REFERENCE_RADIAL_WINDOW_NO_MARK_SPATIAL_DOMINANCE',
 conditional_x_band=['49/50','1'],true_haar_tilt_probability_display=band('49/50','1',256),
 tier3_q_axis_x_display=[float(folded_x.a),float(folded_x.b)],rule_weight_not_probability=True)))
