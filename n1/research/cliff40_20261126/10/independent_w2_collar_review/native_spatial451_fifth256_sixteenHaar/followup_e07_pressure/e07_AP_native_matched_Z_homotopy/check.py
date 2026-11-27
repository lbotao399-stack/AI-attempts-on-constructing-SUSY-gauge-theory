from math import factorial,log
from fractions import Fraction as F
import json
def b(n):
 t=F(4**n,factorial(n));s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
a,A=b(1);u,U=b(2); z,Z=a/4,A/4
assert F(999,10)<z<Z<100
assert F(8192,10**4)<u/A<U/a<F(8193,10**4)
L=6*648
end={k:log(float(z))+((160-k)*log(10)+log(3.16))/L for k in [0,50,100,130,150,160]}
pressure={k:((160-k)*log(10)+log(3.16))/L for k in end}
# True q_n derivative potentially unbounded; rigorous finite-n lower n/s-1 for s<=8.
for n in (80,800,8000):assert F(n,8)-1>0
import itertools
cs=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
h6=sum((1/(4-sum(x)))**6 for x in itertools.product(cs,repeat=3))/216
assert h6==F(874898821103834369795937656099,102650424624344602402068672000000)
fock=(1+15*h6**2+20*h6**3+15*h6**4+h6**6)**216
assert fock<F(127,100)
x=F(1); ex=x
for k in range(1,65): x=x*8/k; ex+=x
assert ex+x*8/F(65)/(1-F(8,66))<2981
assert 2981**3<128**5 and 2981<5**5
assert F(1,12800*2000*400)>F(9,10**11)
assert F(1,2000)*(1-F(39,40)**2)/3>F(9,10**11)
eta=(u/A)**4
assert eta>F(45,100)
m0base=eta/7*F(9,10**11)/2**12
assert m0base>F(14,10**16)
assert F(127,100)/(F(14,10**16)**6)<10**90
print(json.dumps({'native_temporal_plaquettes':L,'true_one_link_Haar_Z8':[float(z),float(Z)],'true_one_link_Haar_mean8':[float(u/A),float(U/a)],'log_base_ratio_decimal_level_to_max_total_u_integral_approx':end,'allowed_excess_integral_beyond_single_link_heat_approx':pressure,'max_Riemann_overhead_in_decades_at_uniform_width_0_01':L*.01/log(10),'unpaired_K0_true_return':float(h6),'unpaired_K0_Fock_trace_bound':float(fock),'unpaired_ratio_to_actual_paired_m0_power6_upper':'1e90','actual_total_log_pressure_budget_nats':70*log(10)+log(3.16),'scope':'Z-sector identity; AP-total practical upper via positive path and exact derivative; no actual pressures measured'}))

