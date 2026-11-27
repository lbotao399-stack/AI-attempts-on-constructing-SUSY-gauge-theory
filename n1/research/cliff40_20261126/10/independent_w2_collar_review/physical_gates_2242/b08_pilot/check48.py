from fractions import Fraction as F
from decimal import Decimal as T,getcontext
from math import factorial
from pathlib import Path
import hashlib,sys,json
PIN="d865ad79af2fd359d8fe4621b4fe99e89262aafb7c83153647bf13de27acc8f8"
def main(p):
 assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==PIN
 N,n,t=48,16,16; h=F(1,12*N**4); assert h<F(1,2592)
 assert N%3==0 and n%3!=0
 assert not any(n%L==0 for L in range(3,n+1,2))
 assert n//2<9
 def exp_upper(x,k):return sum(x**i/factorial(i) for i in range(k+1))+x**(k+1)/factorial(k+1)/(1-x/(k+2))
 assert exp_upper(1/(1-h*h),24)<F(11,4)
 getcontext().prec=45
 print(json.dumps(dict(fine=N,first_coarse=n,original_t=t,original_stencil=[t-1,t,t+1],temporal_block_coordinate=[str(F(j,3))for j in (t-1,t,t+1)],
 native_body_mass_cap="|m|<=1/2592",pilot_exact_negative_probe=str(-h),pilot_zero_probe="0",physical_D_exact_degree=12*N**4-2*t-1,source_ratio_inflation_upper="11/4",
 lifted_gap_lower="1/2592",lifted_pf_lower_bound_exponents={"3":-6*n**4,"2592":-6*N**4},bare_calendar_K0_max=str(T(N).ln()),
 sameK0_as_N36_bare8_beta48=str(8*T(N).ln()/T(36).ln()),
 next_native_L3_uniform_integer_side=False,odd_divisor_ge3=False,alternate_L2_side=n//2,ward_local_tail_min_coarse=9,original_coarse_Ward_direct_applicable=False,
 physical_terminal_coupling_admitted=False,two_outputs_correlated_cert=False,no_samples=True),sort_keys=True))
if __name__=="__main__":main(sys.argv[1])
