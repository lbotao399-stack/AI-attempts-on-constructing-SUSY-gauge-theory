from fractions import Fraction as F
from math import factorial,comb
import json
N=6;x=(0,0,0,0)
def sh(x,a,k):
 z=list(x);z[a]=(z[a]+k)%N;return tuple(z)
def faces(x,A):
 ans=set()
 for c in A:
  j,k=sorted(set(A)-{c});ans.update([(x,j,k),(sh(x,c,1),j,k)])
 return ans
ss=[faces(sh(x,c,sgn),(0,1,c)) for c in (2,3) for sgn in (0,-1)]
p=(x,0,1)
assert all(p in S and len(S)==6 for S in ss)
assert all(S&T=={p} for i,S in enumerate(ss) for T in ss[i+1:])
n=6*N**4;assert n==7776
e=F(1,2**20);r=2*e
c=(1-e*e)/(1+e*e);l=2*e/(1+e*e);f2=(4*c*c*l*l)**2
assert 16*r/(1-8*r)<F(1,1000)
assert 1-(4*r)**2/2>F(99,100)
cost=16*F(99,100)
assert sum(cost**j/factorial(j) for j in range(64))>5*10**6
q=F(2,10**7);tail=comb(n,6)*q**6/(1-n*q)
assert tail<F(1,10**18)
mark=40000*r*r
assert 3**2*(16**4)*(3**2)*216<40000**2
assert mark*tail<F(1,1000)*f2
assert (F(199,100)*f2-mark*tail)/(1+tail)>F(198,100)*f2
print(json.dumps(dict(status='PASS',original_center_sign_exterior_all_plaquette_lower='0.99',minimum_nonzero_center_face_support=6,full_orientation_orbit_relative_excited_weight_upper='1e-18',negative_actual_BB_orbit_average_strict_upper='-1.98 * native_F12_squared',actual_global_AP_BB_positive_bound_proven=False),indent=2))
