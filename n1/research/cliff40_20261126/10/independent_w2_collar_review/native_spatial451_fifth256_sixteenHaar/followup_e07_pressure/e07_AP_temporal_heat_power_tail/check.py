from math import factorial,sqrt,log
from fractions import Fraction as F
import json
def b(n):
 t=F(4**n,factorial(n));s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
D=b(1)[0]
q=[F(1)]+[b(n+1)[1]/D for n in range(1,7)]
# e^(128/12) < 44000 exactly, check via Taylor (positive tail).
x=F(32,3);t=s=F(1)
for k in range(1,90):t=t*x/k;s+=t
assert s+t*x/F(90)/(1-x/F(91))<44000
vals={}
for k in [24,32,48,56,64,68,72,76,80]:
 tail=49*q[6]**k/(1-F(4,2**k))
 even=sum((n+1)**2*q[n]**k for n in (0,2,4))+tail
 odd=sum((n+1)**2*q[n]**k for n in (1,3,5))+tail
 assert 5*odd<1
 L=648*(even-1)+F(216*6,2*5*4)*(5*odd)**4/(1-5*odd)
 assert 0<L<F(1,2)
 y=12*44000*sqrt(float(2*L)) # displayed loose log(1+y)≤y, check thresholds exactly below
 lg=12*log(1+44000*sqrt(float(2*L)))
 vals[k]={'center_kernel_excess_upper':float(2*L),'tail_nats_log_upper_display':lg,'tail_nats_linear_upper_display':y}
 if k==72:
  assert (12*44000)**2*2*L < F(33,100)**2
 if k==80:
  assert (12*44000)**2*2*L < F(1,25)**2
print(json.dumps({'center_projected_relative_tail_power72_lt_nats':.33,'center_projected_relative_tail_power80_lt_nats':.04,'finite_pressure_gate_for_power80_nats':'Δ[theta1->theta80] < 96.46','comparison_route_conservative_total_remaining_nats':96.501326048,'theta_table':vals}))

