from check import F,ln,bessel,N
from itertools import product
from collections import Counter
n=N*N
def occupied(x,y):
 return {(x,y,0),(x,(y+1)%N,0),(x,y,1),((x+1)%N,y,1)}
ps=[p for p in product(range(N),repeat=2) if sum(p)%2==0]
assert len(ps)==n//2
ss=Counter(q for axis in ps for q in occupied(*axis))
assert len(ss)==2*n and set(ss.values())=={1}
i,j=bessel(1,8)
lo,hi=lambda l:bessel(l+1,8)[0]/j,lambda l:bessel(l+1,8)[1]/i
Z=2*i/8
M=1+sum((l+1)**2*lo(l)**6 for l in range(1,9))
# Monotone normalized λ_l and for l>=8 Bessel factorial ratio ≤4/(l+2).
S=1+sum(hi(l)**n for l in range(1,9)) + hi(9)**n/(1-F(4,11)**n)
best=ln(Z)[0]+ln(M)[0]/6-ln(S)[1]/(3*n)
print(dict(beta=8,layer=N,plaquette_matching=len(ps),z0=float(Z),M=float(M),periodic_S_upper_excess=float(S-1),true_p0_lower=float(best),gain=float(best-F('4.5600321904'))))
assert best>F('4.76655131002') and best-F('4.5600321904')>F('.2065191196')
chi=(best-F('3.284345877'))/F(25,16)
B=(12+F(3,1259712))*(3-chi)/4
assert chi>F('.9486') and B<F('6.155')
print(dict(combined_ambient_chi2=float(chi),combined_ambient_B_upper=float(B),remaining_pressure_separation=float(F(25,16)*F('1.3517')-(best-F('3.284345877'))),thermal_gate=False))
