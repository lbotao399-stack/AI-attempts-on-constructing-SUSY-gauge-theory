import json,math
from fractions import Fraction as F
from itertools import product
from collections import Counter
N=6
CAP=F(1,2592)
V=N**4
E=4*V
cos2=[2,1,-1,-2,-1,1]
counts=Counter(sum(2-cos2[i] for i in ks) for ks in product(range(N),repeat=4))
assert counts.pop(0)==1 and min(counts)==1
green=sum(F(2*c,j) for j,c in counts.items())/V
# E(f)≤CAP. Gap=1/2 implies fbar^2≥(1−2CAP)/V.
# Prove fbar - sqrt(CAP*green)≥a using exact rational comparisons:
a=F(1,59)
b=F(1,36)-F(1,80000)
c=b-a
assert b*b <= (1-2*CAP)/V
assert c*c >= CAP*green
delta=F(59,15552)
# sqrt(2 CAP)=1/36; sqrt(E)=72, exactly.
assert F(1,36)**2==2*CAP and 72**2==E
q=(F(1,36)/a+2*delta*72)**2
M=int(16/delta**2)
# Avoid huge decimal integers: exact logarithmic comparison
p_upper=F(M**V)*((q/4)**E)/math.factorial(E)
# Python 3.11+ protects huge base-10 diagnostics by default.
# A decimal exponent is found by exact integer comparison instead.
b10=((p_upper.denominator.bit_length()-p_upper.numerator.bit_length())*30103)//10**5
while p_upper >= F(1,10**(b10-1)):
    b10-=1
while p_upper < F(1,10**b10):
    b10+=1
# b10-1 is a strict decimal exponent.
# Redundant denominator comparison retained below.
assert p_upper < F(1,10**(b10-1))
logs=V*math.log10(M)+E*math.log10(float(q/4))-math.lgamma(E+1)/math.log(10)
print(json.dumps(dict(volume=V,links=E,laplacian_double_degree_histogram=dict(sorted(counts.items())),
   green_diagonal=str(green),a=str(a),mass_cap=str(CAP),net_radius=str(delta),
   net_size_upper=M,sum_squared_defect_bound=str(q),probability_log10_upper_diagnostic=logs,
   exact_probability_strictly_below_10_to_minus=b10-1),indent=2))
