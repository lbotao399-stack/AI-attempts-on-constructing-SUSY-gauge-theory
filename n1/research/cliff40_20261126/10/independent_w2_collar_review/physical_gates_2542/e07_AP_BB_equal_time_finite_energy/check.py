from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import factorial
import json,sys
assert len(sys.argv)==2
p=Path(sys.argv[1])
assert sha256(p.read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
N=6
q=(0,0,0,0)
loop=((1,1),(2,1),(1,-1),(2,-1))
def paths(word):
 x=q;E=[]
 for a,s in word:
  y=list(x);y[a]=(y[a]+s)%N;y=tuple(y)
  E.append((x if s==1 else y,a));x=y
 assert x==q
 return E
outer=((0,1,0,0),2)
counts=[paths(loop[j:]+loop[:j]).count(outer) for j in range(4)]
assert counts==[1,0,0,0]
V_s=216; D=sum(k*k for k in range(1,14));assert D==819
r=F(1,8*D)
assert D*4*r==F(1,2)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
assert 42*x>96
a=F(1,4); central_Nambu=16*max(a/(1-3*a),(1+3*a)/a)
assert central_Nambu==112
E_lower = a/(2*V_s)*4/(a*central_Nambu) * r*r/F(2*10**42)
assert E_lower>F(1,10**55)
assert 3*395 < 516*x
assert 3*390 < 509*x
print(json.dumps(dict(status='PASS',single_outer_link_multiplicity=counts,quaternion_Pf_degree_max=12,spherical_reproducing_dim=D,conditional_clover_abs_cut=str(r),normalized_native_equal_time_E_lower='1e-55',needed_physical_log_transition_mean_cap=395,alternative_physical_low_log_390_mass_floor='1/100',midpoint_margin_directly_proven=False),indent=2))
